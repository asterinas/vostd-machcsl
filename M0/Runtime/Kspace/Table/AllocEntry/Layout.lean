import M0.Runtime.Metadata.Spills
import M0.Runtime.Kspace.Table.AllocEntry.Spec
import M0.Runtime.Kspace.Table.Enter.Setup

/-! Layout facts for any aligned stack position with room for the
caller and the callee. The return words live strictly below the mutable
entry, and the parent level resides outside the stack. -/
namespace M0.Runtime.Kspace.Table.AllocEntry
open MachCSL M0.Early Allocation Metadata Metadata.Borrow
open Pool.Transfer (Slots)

set_option maxRecDepth 65536
set_option maxHeartbeats 1700000

variable {b : BootConfig} {s t : State} {root value : PAddr} {d idx : Nat} {l : BitVec 8}

namespace Room
variable (r : Room d)
include r

theorem area : Slots.Area d 24 72 slots :=
  Slots.area _ _ _ _ r.aligned (by have := r.upper; omega) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

theorem base : (spill d).toNat = initStackPA.toNat + (d+24) := by
  unfold spill
  rw [← Stack.plus]
  exact r.area.start

theorem endBound : (spill d).toNat + 72 ≤ initStackPA.toNat + initStackSize := by
  rw [r.base]
  have := r.upper
  omega

theorem below : (spill d).toNat + 72 ≤ initRoPA.toNat :=
  Nat.le_trans r.endBound (by decide +kernel)

theorem frame : Enter.Layout (top d) :=
  Enter.layout (d+96) (by have := r.aligned; omega) r.upper

theorem pastSpills : (spill d).toNat + 72 = (physical (top d)).toNat := by
  have := r.upper
  rw [r.base, top,(Slots.slot (d+96) (by have := r.aligned; omega) (by omega)).2]
  omega

theorem saved (space : Walk.StackSpace s.mem) :
    Saved s.regs d (install s.mem (spills d s.regs)) :=
  StackStores.spill s.regs (Stack.addr d) slots space r.area.ready r.area.apart (by decide +kernel)

theorem writes (s : State) : Writes s.mem (install s.mem (spills d s.regs)) (spill d) 72 := by
  rw [spill,← Stack.plus]
  exact StackStores.footprint _ _ _ _ r.area.bounds

theorem away (p : Plan b) (f : Slot.Frame b root) :
    apart (spill d) 72 (Slot.pa b root 0 + 3) 1 := by
  apply Or.inl
  have endp := r.endBound
  have stack : initStackPA.toNat + initStackSize ≤ Input.Tail.apPA.toNat := by decide +kernel
  have desc := f.afterDataAt p 0 (by decide)
  have eq := Slot.fieldNat (f.paAligned p 0 (by decide)) (i := 3) (by decide)
  change (spill d).toNat + 72 ≤ (Slot.pa b root 0 + BitVec.ofNat 64 3).toNat
  rw [eq]
  omega

end Room

theorem words (h : Ready b s root d idx value l) (w : Writes s.mem t.mem (spill d) 72) :
    PadIntegral.Read imageBank t.mem (top d) 8 (Slot.va root 0) ∧
    PadIntegral.Read imageBank t.mem (top d+8) 8 (top d) ∧
    PadIntegral.Read imageBank t.mem (top d+16) 8 value ∧
    PadIntegral.Read imageBank t.mem (top d+24) 8 (Enter.ord idx) := by
  have done := h.room.pastSpills
  have f := h.room.frame
  refine ⟨⟨h.input.frame.1,w.keep h.input.frame.2 (.inl (Nat.le_of_eq done))⟩,
    ⟨h.input.parent.1,w.keep h.input.parent.2 (.inl ?_)⟩,
    ⟨h.input.pte.1,w.keep h.input.pte.2 (.inl ?_)⟩,
    ⟨h.input.index.1,w.keep h.input.index.2 (.inl ?_)⟩⟩
  · rw [f.first]; omega
  · rw [f.second]; omega
  rw [f.third]; omega

end M0.Runtime.Kspace.Table.AllocEntry
