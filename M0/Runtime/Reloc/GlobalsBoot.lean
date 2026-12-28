import M0.Runtime.Reloc.GlobalsFrame
import M0.DeviceTree.Memory.Regions

/-! Recover the complete set of allocator, logger and processor globals
at the ISA entry from initial memory. Each stage supplies a frame rule
for words outside its own stack and table writes. -/

variable {allowHigh : Bool}

namespace M0.Runtime.Input
open MachCSL LeanRV64D M0.Early Geometry Reloc

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw) {img : Image} {n x y search : Nat}

def collectBlocks (n search x y : Nat) := reservationPoint n search + (4 + (x+3) + y)

/-- State at the final producer branch. RAM and image records are live,
as are the initrd result, the FDT header and the free table slot. -/
theorem collectGlobals (h : Suitable i.config allowHigh) (ok : i.tailOK img = true)
    (mapped : pa.toNat + dt.size ≤ 2^39) (hn : Node.NoLeadingNop dt)
    (trace : Reloc.Args.Verified img dt n) (cert : Discover.check img dt search = true)
    (tables : Reserve.Verified img dt x y) :
    ∃ v st, program.run i.config.ram KA.nodeFind (i.commonStart img) (collectBlocks n search x y) =
      some (CollectEnd.pc,v) ∧ CollectEnd.Source i.config v ∧ Bridge.Saved v.mem ∧
      Discover.Published img pa dt v.mem ∧
      (∀ {a k z}, Report.Word (Args.memory i img st) a k z → Globals.Safe a k →
        Report.Word v.mem a k z) := by
  obtain ⟨s,atMem⟩ := i.atMemory h ok mapped hn trace
  obtain ⟨st,origin⟩ := atMem.origin
  obtain ⟨r,_,reservations,ram⟩ := i.ramFromMemoryFrame h ok mapped hn atMem cert
  obtain ⟨bound,⟨_,lookup,empty⟩,_,check,absent⟩ := tables
  obtain ⟨v,openMap,ready,setup⟩ := Reserve.prepareFrame i (i.plan h) ok reservations bound
  obtain ⟨w,first,init,kernel⟩ := Reserve.kernelFrame i h ok mapped hn ready lookup empty
  obtain ⟨t,last,src,saved,pub,finish⟩ := Reserve.collectFrame i h ok mapped hn init check absent
  have path := Replay.Program.chain (Replay.Program.chain openMap first) last
  refine ⟨t,st,Replay.Program.chain reservations.reached path,src,saved,pub,?_⟩
  intro a k z old safe
  obtain ⟨parser,far,decode,map,collect,_⟩ := safe
  have atRAM := ram (origin.keep old parser) far decode
  exact finish (kernel (setup atRAM map) far collect) far

theorem extensionFrame (h : Suitable i.config allowHigh) (ok : i.tailOK img = true)
    (mapped : pa.toNat + dt.size ≤ 2^39) (hn : Node.NoLeadingNop dt)
    (trace : Reloc.Args.Verified img dt n) (cert : Discover.check img dt search = true)
    (tables : Reserve.Verified img dt x y) :
    ∃ t st, i.AtExtension img (regionBlocks n search x y) t ∧
      Discover.Published img pa dt t.mem ∧
      (∀ {a k z}, Report.Word (Args.memory i img st) a k z → Globals.Safe a k →
        Report.Word t.mem a k z) := by
  obtain ⟨v,st,first,src,saved,pub,keep⟩ := i.collectGlobals h ok mapped hn trace cert tables
  obtain ⟨t,last,d⟩ := Parser.finish (i.plan h) (Parser.dtbSize i) src saved
  have path := Replay.Program.chain first last
  rw [show collectBlocks n search x y + 5386 = regionBlocks n search x y by
    simp only [collectBlocks,regionBlocks,Reserve.blocks,Nat.add_assoc]] at path
  have space := (i.spaceCommon img (i.plan h).end_le).transport (Allocation.runShape path)
  exact ⟨t,st,⟨path,space,d.stack,d.link,d.gp,d.info,d.caller,d.outer,d.status,d.regions⟩,
    Globals.preserved pub src.sep (Reserve.top ok) d.keep,
    fun old safe => d.keep (keep old safe) safe.2.2.2.2.2⟩

theorem extensionGlobals (h : Suitable i.config allowHigh) (ok : i.tailOK img = true)
    (mapped : pa.toNat + dt.size ≤ 2^39) (hn : Node.NoLeadingNop dt)
    (trace : Reloc.Args.Verified img dt n) (cert : Discover.check img dt search = true)
    (tables : Reserve.Verified img dt x y) (image : Reloc.Globals.imageOK img = true) :
    ∃ t, i.AtExtension img (regionBlocks n search x y) t ∧
      Discover.Published img pa dt t.mem ∧ Reloc.Globals i.config t.mem := by
  obtain ⟨t,st,atExt,published,keep⟩ := i.extensionFrame h ok mapped hn trace cert tables
  exact ⟨t,atExt,published,
    Globals.assemble i atExt.space.sep published ((Globals.atArgs i h image st).move keep) image⟩

end M0.Runtime.Input
