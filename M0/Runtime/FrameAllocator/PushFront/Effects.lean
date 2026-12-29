import M0.Runtime.FrameAllocator.PushFront.Count

/-! Localize every store in one of four physical areas. The
callee-save slots lie below all of these areas. -/
namespace M0.Runtime.FrameAllocator.PushFront
open MachCSL M0.Early Allocation Metadata Metadata.Borrow
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 1500000

variable {b : BootConfig} {r : RegMap} {s t : State} {lo : PAddr} {k : Nat} {id total : PAddr}

theorem effect (l : Layout b lo k) (h : Tagged b r s t lo k id total) :
    Effect b lo k s.mem (counted b lo k id total t).mem := by
  obtain ⟨m,counter,init⟩ := h.trace
  have setTag := Writes.store t.mem (Slot.pa b lo 7) 8 id
  have publish := publishEdit l t.mem id
  have pointers := linksEdit l (withTail b lo k id t.mem)
  have length := Writes.store (linked b lo k id t).mem (field k 16) 8 1
  have sum := Writes.store (incLength k (linked b lo k id t).mem) totalPA 8 (total+Buddy.size k)
  refine ⟨counter.toShape.trans (init.toShape.trans (setTag.toShape.trans (publish.toShape.trans
    (pointers.toShape.trans (length.toShape.trans sum.toShape))))),?_⟩
  intro p len v old away list amount desc
  apply sum.keep _ amount
  apply (length.widen (l.fieldBound 16).1 (l.fieldBound 16).2).keep _ list
  apply (pointers.widen (Nat.le_refl _) (by omega)).keep _ desc
  apply (publish.widen (Nat.le_refl _) (by omega)).keep _ list
  have pos := l.position 7
  apply (setTag.widen (by omega) (by omega)).keep _ desc
  exact (init.widen (l.fieldBound 24).1 (l.fieldBound 24).2).keep (counter.keep old away) list

theorem linkedShape (l : Layout b lo k) (t : State) (id : PAddr) :
    Shape t.mem (linked b lo k id t).mem :=
  (postPublish l _ id).trans (linksEdit l _).toShape

theorem countKeep {p : PAddr} {v}
    (old : Word (linked b lo k id t).mem p 8 v)
    (before : apart (field k 16) 8 p 8)
    (last : apart totalPA 8 p 8) :
    Word (counted b lo k id total t).mem p 8 v :=
  other (other old before 1) last _

theorem descriptor {j : Nat} {value : PAddr} (l : Layout b lo k)
    (old : Word (linked b lo k id t).mem (Slot.pa b lo j) 8 value) (hj : j < 8) :
    Word (counted b lo k id total t).mem (Slot.pa b lo j) 8 value :=
  countKeep old (.inl (l.before 16 j (by decide) hj)) (.inl (l.upperAt j hj))

theorem middle {j : Nat} {value : PAddr} (l : Layout b lo k)
    (old : Word t.mem (Slot.pa b lo j) 8 value) (low : 2 ≤ j) (high : j < 7) :
    Word (counted b lo k id total t).mem (Slot.pa b lo j) 8 value := by
  have pos := l.position j (by omega)
  have edge := l.below
  have endAt := l.upperAt j (by omega)
  apply descriptor l _ (by omega)
  apply (linksEdit l _).keep _ (.inl (by omega))
  apply (publishEdit l _ id).keep _ (.inl (by omega))
  exact other old (l.cells 7 j (by decide) (by omega) (by omega)) id

end M0.Runtime.FrameAllocator.PushFront
