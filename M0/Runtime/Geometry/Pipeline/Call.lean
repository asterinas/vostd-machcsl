import M0.Runtime.Geometry.Pipeline.Features
import M0.Runtime.Geometry.Dispatch

/-! Execute the complete allocator function on the same live memory as
the ISA probe. Include the call, lock acquisition and release. Project
the selected descriptor back to the full memory, including the spill
slot shared by later calls. -/

namespace M0.Runtime.Geometry.Pipeline
open MachCSL LeanRV64D M0.Bare M0.Mapped M0.Early M0.Regions.Normalize
open M0.Runtime.Geometry.Normalize M0.FrameMeta

set_option maxHeartbeats 3200000
set_option maxRecDepth 65536

open M0.Runtime.Allocation M0.Runtime.Geometry.Selection
open private M0.Runtime.Geometry.Selection.callRaw M0.Runtime.Geometry.Selection.claim
  M0.Runtime.Geometry.Selection.atomic from M0.Runtime.Geometry.Publish
open private M0.Runtime.Geometry.Selection.smaller from M0.Runtime.Geometry.Source
open private M0.Runtime.Geometry.Selection.included from M0.Runtime.Geometry.Selection.Published

variable {rs : List Region} {top : Nat} {b : BootConfig} {s t : State}
  {m : Memory} {vs : Bytes}

def visits (rows : List Region) :=
  (pre ++ trace vacant rows) ++ (finish (vacant.select rows).hasHigh).flatten

structure CallTrace (b : BootConfig) (rows : List Region) (s t : State) : Prop where
  steps : ∃ q, program.run b.ram Allocator.callPC s 3 = some (Allocator.checkPC,q) ∧
    Early.run Allocator.checkPC q (visits rows) b.ram = some (Allocator.retPC,t)

/-- The smaller allocator view agrees with the surrounding memory at
each actual access, even where the stack crosses a span boundary. -/
structure Selected (rows : List Region) (m : Memory) (t : State) : Prop where
  gp : bootGP t.regs
  check : ∃ small vs, Geometry.Aligned.Rel small t.mem ∧
    inspectFor (vacant.select rows) ⟨t.regs,small⟩ = some (Allocator.tableMem vs) ∧
    encodes (slice vs 0x38) rows
  shape : t.mem.map View.area = m.map View.area
  keep : ∀ {a n v}, Report.Word m a n v → Selection.Stable a n → Report.Word t.mem a n v

private theorem selectedFields {small : Memory} {bank : RamBank}
    (b : Backed rs bank) (rel : Geometry.Aligned.Rel small t.mem)
    (inspect : inspectFor (vacant.select rs) ⟨t.regs,small⟩ = some (Allocator.tableMem vs)) :
    Fields b.arena t.mem b.arena.lowBase := by
  have f := payloadAtReturn (s := ⟨t.regs,small⟩) b.arena inspect
  obtain ⟨v,stack⟩ := f.stack
  have flag := Geometry.Aligned.word rel (by decide +kernel) f.flag
  refine ⟨⟨v,Geometry.Aligned.word rel ?_ stack⟩,wholeWord rel.2.1 ⟨_,flag⟩,flag,
    Geometry.Aligned.word rel ?_ f.active,Geometry.Aligned.word rel ?_ f.base,
    Geometry.Aligned.word rel ?_ f.limit,Geometry.Aligned.word rel ?_ f.second,
    Geometry.Aligned.word rel ?_ f.high,Geometry.Aligned.word rel ?_ f.cursor,
    Geometry.Aligned.word rel ?_ f.last⟩
  all_goals decide +kernel

theorem Selected.fields {bank : RamBank} (out : Selected rs m t) (b : Backed rs bank) :
    Fields b.arena t.mem b.arena.lowBase := by
  obtain ⟨_,_,rel,ins,_⟩ := out.check
  exact selectedFields b rel ins

theorem Input.call (h : Input rs top) (image : imageBank.Within b.ram)
    (a : AtCall b rs top s vs) :
    ∃ t, CallTrace b (Search.result rs top) s t ∧ Selected (Search.result rs top) s.mem t := by
  obtain ⟨xs,d,bytes,rel,has⟩ := projectMemory a.space a.lock a.status a.level
  have enc := (Metadata.publishedTable_iff a.space.sep
    (M0.Runtime.Geometry.Selection.smaller has) h.capacity).mp a.table.fields
  obtain ⟨q,ys,enter,sp,ha,hv,ret⟩ :=
    M0.Runtime.Geometry.Selection.callRaw s.regs xs d bytes a.stack
  obtain ⟨u,raw,post⟩ := runTable image (soundRows h.table) h.nonempty h.capacity q ys d bytes enc
  have eq : entryState q ys d bytes = ⟨q.set 11 0,held ys d bytes⟩ := by
    rw [entryState,setupRegs,set_known q _ _ sp,set_known q _ _ ha,set_known q _ _ hv,
      Regions.Dram.unchanged _ ret]
    rfl
  rw [eq] at raw
  have gp1 := Early.run_preserves (k := 3) (by decide +kernel) enter
  have sub := M0.Runtime.Geometry.Selection.included (Search.result rs top)
    (vacant.select (Search.result rs top)).hasHigh
  have gp2 := Early.run_preserves (k := 3) (List.all_eq_true.mpr fun i hi =>
    List.all_eq_true.mp (show Early.keeps 3 tableSites = true by decide +kernel) i (sub hi)) raw
  have gp3 : bootGP u.regs := gp2.trans ((show q.get 3 = s.regs.get 3 from gp1).trans a.gp)
  have entry := View.sites_bank (Selection.backing (m := work xs d bytes) image rfl) enter
  have w := M0.Runtime.Geometry.Selection.claim ys d bytes
  obtain ⟨m1,out1,h1,fr1,_,dom1⟩ := Geometry.Aligned.run (s := ⟨s.regs,work xs d bytes⟩) rel entry
  obtain ⟨m2,out2,h2⟩ := Geometry.Aligned.access (a := Allocator.lockPA) (n := 4) h1
    (by decide +kernel) w
  obtain ⟨m3,out3,h3,fr3,_,dom3⟩ := Geometry.Aligned.run (s := ⟨q.set 11 0,held ys d bytes⟩) h2 raw
  have before := Replay.Program.of_sites callSites out1
  have amo := M0.Runtime.Geometry.Selection.atomic ha hv b.ram out2
  have prelude := transfer before (Allocation.first (k := 0) amo rfl)
  refine ⟨⟨u.regs,m3⟩,⟨_,prelude,out3⟩,gp3,⟨u.mem,bytes,h3,post,enc⟩,
    dom3.trans ((View.shape out2).trans dom1),?_⟩
  intro x k v old outside
  have away : View.outside (held ys d bytes) x k := by
    unfold View.outside
    rw [View.shape w]
    exact outside
  exact fr3 away (View.keep out2 (fr1 outside old) (View.outside_access w outside))

end M0.Runtime.Geometry.Pipeline
