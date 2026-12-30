import M0.Runtime.Kspace.Table.Cursor.Dfs.Start.Spec

/-! The DFS stack frame uses the standard thirteen-register spill.
The descriptor pointer and the live metadata lie above its footprint. -/
namespace M0.Runtime.Kspace.Table.Cursor.Dfs.Start
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Iris
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000

open Pool.Transfer
open PadIntegral (Read core move literal branch)
variable {b : BootConfig} {s t u : State} {a : PAddr} {d : Nat}
    {m : Memory} {l : BitVec 8}
variable {r : Slice}

def pushed (s : State) (d : Nat) := Callee.Frame.pushed bytes (sp d) s

def loaded (s : State) (d : Nat) (a : PAddr) :=
  ((pushed s d).set 18 (s.regs.get 11)).set 21 (Slot.va a 0)

namespace Room
variable (h : Room d)
include h

theorem saved : Slots.Area (d-128) 24 104 (Callee.Frame.slots bytes) := by
  obtain ⟨al,lo,hi⟩ := h
  exact Slots.area _ _ _ _ (by omega) (by omega) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

theorem layout : Callee.Frame.Layout bytes (sp d) :=
  ⟨h.saved.ready,h.saved.bounds,h.saved.apart⟩

theorem slot (i : Nat) (al : i % 8 = 0 := by decide) (hi : i + 8 ≤ 128 := by decide) :
    Slots.valid (sp d + BitVec.ofNat 64 i) ∧
      (physical (sp d + BitVec.ofNat 64 i)).toNat = initStackPA.toNat + (d-128 + i) := by
  rw [sp,Stack.plus]
  obtain ⟨_,_,_⟩ := h
  exact Slots.slot _ (by omega) (by omega)

theorem top :
    (Callee.Frame.first bytes (sp d)).toNat + 104 = initStackPA.toNat + d := by
  have start : (Callee.Frame.first bytes (sp d)).toNat = initStackPA.toNat +
      (d-128+24) := h.saved.start
  have := h.lower
  omega

theorem beginAt : (physical (sp d)).toNat + 128 = initStackPA.toNat + d := by
  have first := (h.slot 0).2
  rw [BitVec.add_zero] at first
  have := h.lower
  omega

theorem pushEdit (s : State) : Writes s.mem (pushed s d).mem (physical (sp d)) 128 := by
  have := h.top
  have := h.beginAt
  exact (Callee.Frame.footprint s h.layout).widen (by omega) (by omega)

end Room

theorem pushRun (h : Ready b s a d r) :
    Early.run entry s prologue imageBank = some (savePC,pushed s d) := by
  have adjust : s.regs.get 2 + (-bytes).signExtend 64 = sp d := by
    rw [h.stack,show (-bytes).signExtend 64 = -BitVec.ofNat 64 128 by decide +kernel]
    exact Stack.minus h.room.lower
  exact Callee.Frame.run (by kernel_rfl) adjust h.space h.room.layout

theorem beforeRun (h : Ready b s a d r) :
    Early.run entry s before imageBank = some (levelPC,loaded s d a) := by
  refine Early.run_chain (pushRun h) ?_
  have ptr : Read imageBank (pushed s d).mem (s.regs.get 12) 8 (Slot.va a 0) :=
    ⟨h.ptr.1,(h.room.pushEdit s).keep h.ptr.2 (.inl (Nat.le_trans (Nat.le_of_eq h.room.beginAt) h.above))⟩
  apply Instruction.link (ops := rv_ops% save) (by kernel_rfl)
  erw [move (s.regs.get 11),Segment.deref ptr]
  rfl

theorem keepLevel (h : Ready b s a d r) (p : Plan b) (edits : Writes s.mem t.mem (physical (sp d)) 128) :
    Word t.mem (Slot.pa b a 0 + 3) 1 r.depth.level := by
  apply edits.keep h.level
  have := h.room.upper
  have := h.room.beginAt
  have above := h.frame.afterDataAt p 0 (by decide)
  have after : (Slot.pa b a 0 + 3).toNat = (Slot.pa b a 0).toNat + 3 :=
    Slot.fieldNat (i := 3) (h.frame.paAligned p 0 (by decide)) (by decide)
  have sep : initStackPA.toNat + initStackSize ≤ Input.Tail.apPA.toNat := by decide +kernel
  exact .inl (by omega)

end M0.Runtime.Kspace.Table.Cursor.Dfs.Start
