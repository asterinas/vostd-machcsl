import M0.Runtime.Kspace.Table.Boot.Linear.TailWrite
import M0.Runtime.Kspace.Table.Boot.Install.Leaf.Spec
import M0.Runtime.Kspace.Table.Boot.Install.Restore

/-! Both small-page cases unwind the same two replacement frames.
Entry::replace leaves the stack unchanged. The next return publishes
a single absent-item discriminant below the mapper's saved registers. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open DirectMap
open Iris

set_option maxRecDepth 32768
set_option maxHeartbeats 1800000

variable {exec : Bool}
variable {b : BootConfig} {w y t j z : State} {child word : PAddr} {l : Page} {r : RegMap}

variable {pre : State} {pa va : PAddr} {i : Nat} {n : BitVec 16}

structure TailReturned (w y t j : State) : Prop where
  trace : Install.Insert.Returned w y t j

namespace TailReturned

variable (h : TailReturned w y t j)
include h

theorem stack : j.regs.get 2 = DirectMap.Enter.sp cursorDepth := by
  obtain ⟨_,_,_,out⟩ := h.trace
  exact out.stack

theorem result : PadIntegral.Read imageBank j.mem (DirectMap.Enter.sp cursorDepth + 24) 8 2 := by
  obtain ⟨_,_,_,out⟩ := h.trace
  exact out.result

theorem space : Walk.StackSpace j.mem := by
  obtain ⟨_,_,_,out⟩ := h.trace
  exact out.space

theorem writes :
    Writes t.mem j.mem (physical (DirectMap.Enter.sp cursorDepth + 24)) 8 := by
  obtain ⟨_,_,same,out⟩ := h.trace
  rw [← same]
  exact out.writes

theorem regs (k : BitVec 5) :
    j.regs.get k = if k ∈ Replace.Return.restored then w.regs.get k
      else if k = 10 then 2 else if k = 11 then 1 else t.regs.get k := by
  obtain ⟨_,entry,_,out⟩ := h.trace
  rw [out.regs,entry.regs]
  have sub : ∀ i ∈ ([1,2,8,9] : List (BitVec 5)), i ∈ Replace.Return.restored := by
    decide +kernel
  by_cases test : k ∈ Replace.Return.restored
  · rw [ite_eq_left test,ite_eq_left test]
  rw [ite_eq_right (mt (sub k) test)]

theorem cursorAt (call : SlotBranch pre w) :
    j.regs.get 8 = Stack.addr cursorDepth + 48 := by
  rw [h.regs,ite_eq_left (by decide : (8 : BitVec 5) ∈ Replace.Return.restored)]
  exact call.savedCursor

theorem aboveAt (p : Plan b) (frame : Slot.Frame b child) (visit : Install.Leaf.Visit w y l va i)
    (write : Install.Insert.Post b y t child l pa word i n exec) {q : PAddr} {k : Nat} {x : BitVec (8*k)}
    (old : Report.Word w.mem q k x)
    (lo : initStackPA.toNat + (cursorDepth-160+32) ≤ q.toNat)
    (hi : q.toNat + k ≤ initStackPA.toNat + initStackSize) : Report.Word j.mem q k x := by
  obtain ⟨_,_,same,out⟩ := h.trace
  exact write.aboveAfterReturn p frame
    (PTE.Return.visitWrites cursorRoom (by decide +kernel) visit) same out old lo hi

theorem savedAt (p : Plan b) (frame : Slot.Frame b child) (visit : Install.Leaf.Visit w y l va i)
    (write : Install.Insert.Post b y t child l pa word i n exec) (before : DirectMap.Enter.Saved cursorDepth r w.mem) :
    DirectMap.Enter.Saved cursorDepth r j.mem := by
  obtain ⟨_,_,same,out⟩ := h.trace
  exact write.savedAfterReturn p frame
    (PTE.Return.visitWrites cursorRoom (by decide +kernel) visit) same out before

theorem cursor (args : CheckedSlot b z w child l) :
    j.regs.get 8 = Stack.addr cursorDepth + 48 := by
  obtain ⟨_,_,call⟩ := args.trace
  exact h.cursorAt call

theorem above (p : Plan b) (frame : Slot.Frame b child) (visit : SlotCall b w y l)
    (write : TailWrite b y t child word l) {q : PAddr} {k : Nat} {x : BitVec (8*k)}
    (old : Report.Word w.mem q k x)
    (lo : initStackPA.toNat + (cursorDepth-160+32) ≤ q.toNat)
    (hi : q.toNat + k ≤ initStackPA.toNat + initStackSize) : Report.Word j.mem q k x := by
  exact h.aboveAt p frame visit write.post old lo hi

theorem saved (p : Plan b) (frame : Slot.Frame b child) (visit : SlotCall b w y l)
    (write : TailWrite b y t child word l) (before : DirectMap.Enter.Saved cursorDepth r w.mem) :
    DirectMap.Enter.Saved cursorDepth r j.mem := by
  exact h.savedAt p frame visit write.post before

end TailReturned

theorem tailReturnAt [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (image : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K) (p : Plan b) (frame : Slot.Frame b child)
    (call : SlotBranch pre w) (visit : Install.Leaf.Visit w y l va i)
    (write : Install.Insert.Post b y t child l pa word i n exec) :
    ∃ j, Binary.path phys K cpu cfg PTE.Write.exitPC (t.own cpu) Install.returnRows
      DirectMap.Branch.replaceReturn (j.own cpu) ∧ TailReturned w y t j := by
  have caller := PTE.Return.Caller.ofVisit cursorRoom (by decide +kernel) visit call.first
  have link : jumpPc (w.regs.get 1) = DirectMap.Branch.replaceReturn := by
    rw [call.ra]
    decide +kernel
  obtain ⟨j,path,out⟩ := Install.Insert.returns cpu hc image access p frame caller write call.stack link
  exact ⟨j,path,⟨out⟩⟩

theorem tailReturn [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (image : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K) (p : Plan b) (frame : Slot.Frame b child)
    (args : CheckedSlot b z w child l) (visit : SlotCall b w y l)
    (write : TailWrite b y t child word l) :
    ∃ j, Binary.path phys K cpu cfg PTE.Write.exitPC (t.own cpu) Install.returnRows
      DirectMap.Branch.replaceReturn (j.own cpu) ∧ TailReturned w y t j := by
  obtain ⟨_,_,call⟩ := args.trace
  exact tailReturnAt cpu hc image access p frame call visit write.post

end M0.Runtime.Kspace.Table.Boot.Linear
