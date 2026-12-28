import M0.Runtime.Geometry.Pipeline.Link
import M0.Certificates.Certificate

/-! Instantiate the variable-table proof directly at the live producer.
The certificate supplies the DTB and ISA probes. The records, stack,
published table and allocator input are outputs of earlier instructions. -/
namespace M0.Runtime.Input
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Regions M0.Regions.Normalize
open Geometry Geometry.Pipeline Reloc Iris M0.Runtime.Geometry.Normalize
open private M0.Runtime.Geometry.Parser.frame from M0.Runtime.Geometry.Parser

set_option maxHeartbeats 4200000
set_option maxRecDepth 65536

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat} {img : Image}
    (i : Input machine dt pa fw) {allowHigh : Bool}

/-- Collection includes computing all three records and the end-of-RAM
scan. Both AP layouts share this exact producer. -/
theorem collected (c : Certificate img dt i.config.harts)
    (geo : Suitable i.config allowHigh) (ok : i.tailOK img = true) :
    ∃ s, program.run i.config.ram KA.nodeFind (i.commonStart img)
        (collectBlocks c.args c.memoryBlocks c.reserved c.initrd + 35) = some (Pipeline.start,s) ∧
      Boot i img s.mem ∧ Aligned (BootSweep.input (layoutFor i.config)) i.config.ram.limit s ∧
      Bridge.Saved s.mem := by
  have p := i.plan geo
  obtain ⟨v,st,head,src,saved,pub,keep⟩ := i.collectGlobals geo ok (i.mappedOfSuitable geo)
    c.header c.chosen c.ram c.tables
  obtain ⟨u,add,rows,f,fr⟩ := Geometry.Parser.prepare p (Geometry.Parser.dtbSize i) src saved
  obtain ⟨s,scan,a⟩ := Alignment.run p.layout rows
  have run := Replay.Program.chain head (Replay.Program.chain add scan)
  have shape := Allocation.runShape run
  have space := (i.spaceCommon img p.end_le).transport shape
  have preserve : ∀ {x n z}, Report.Word v.mem x n z → Bridge.Stable x n →
      Report.Word s.mem x n z := fun w outside => a.keep (fr w outside) outside.1.1
  have projected := Globals.preserved pub src.sep (Reserve.top ok) preserve
  have values : Globals.Saved s.mem := (Globals.atArgs i geo c.globals st).move
    fun w h => preserve (keep w h) h.2.2.2.2.2
  have links : Return.Links s.mem :=
    ⟨a.keep f.links.ra (by decide +kernel),a.keep f.links.info (by decide +kernel),
      a.keep f.links.flag (by decide +kernel),a.keep f.links.tail (by decide +kernel)⟩
  have rest := M0.Runtime.Geometry.Parser.frame (stable := Alignment.Stable) f a.shape a.keep
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) links
  exact ⟨s,run,⟨space,shape,projected,values.lock,values.level,values.isa⟩,
    Boot.aligned p.layout rows.sep a,rest⟩

/-- A single MachCSL path from the shared DTB entry to the allocator
return. The last memory supplies exactly the fields used by AP setup. -/
theorem certifiedAllocator [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] (cpu : CPU) {cfg : MConf} (hc : Config (GF := GF) cfg)
    (c : Certificate img dt i.config.harts)
    (geo : Suitable i.config allowHigh) (ok : i.tailOK img = true) :
    ∃ s t : State, path (GF := GF) cpu cfg KA.nodeFind ((i.commonStart img).own cpu)
      allCode Allocator.retPC (t.own cpu) ∧
      program.run i.config.ram KA.nodeFind (i.commonStart img)
        (collectBlocks c.args c.memoryBlocks c.reserved c.initrd + 35) = some (Pipeline.start,s) ∧
      FullTrace i.config (BootSweep.input (layoutFor i.config)) i.config.ram.limit c.features s t ∧
      Allocation.Fields i.config t.mem (Allocation.table i.config) := by
  obtain ⟨s,run,env,a,saved⟩ := i.collected c geo ok
  have v := i.validLayout geo
  obtain ⟨t,tr⟩ := (Boot.input v).full geo ok (i.mappedOfSuitable geo) c.header c.probe env a saved
  refine ⟨s,t,?_,run,tr,Boot.fields v geo.prefer tr⟩
  have first := program.sound cpu hc i.supported.bank run
  refine Replay.Program.embed (first.append (tr.path cpu hc i.supported.bank)) ?_
  intro row h
  rcases List.mem_append.mp h with left | right
  · exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inl left)))
  exact right

end M0.Runtime.Input
