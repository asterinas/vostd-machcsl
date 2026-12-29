import M0.Runtime.FrameAllocator.PushFront.More.Effects
import M0.Runtime.FrameAllocator.PushFront.Proof

/-! After counting and restoring the caller's registers the new
head points forward to the old one, and the old head points back.
No cardinality assumption is needed for these pointer equalities. -/
namespace M0.Runtime.FrameAllocator.PushFront.More
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Metadata Metadata.Borrow Iris
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 1600000

variable {b : BootConfig} {r : RegMap} {s : State} {lo : PAddr} {k : Nat}
    {prev id len total tail : PAddr}

theorem afterCount {a v} (w : Word (installed b lo k prev id s).mem a 8 v)
    (left : apart (field k 16) 8 a 8) (right : apart totalPA 8 a 8) :
    Word (result b lo k prev id len total s).mem a 8 v :=
  other (other w left (len+1)) right _

theorem occupied (l : Layout b lo k) (d : Layout b prev k)
    (h : Ready b r s lo k prev id len total tail) :
    Occupied b (result b lo k prev id len total s).mem k lo id (len+1) (total+Buddy.size k) tail := by
  have room := updated b lo k prev id s
  have tree := linksEdit l (update b lo k prev id s).mem (Unused.cursor prev)
  have all := room.trans tree.toShape
  have fieldKeep {j x : PAddr} (ok : j ∈ [0,8,16,24]) (d0 : apart 0 8 j 8)
      (d16 : apart 16 8 j 8) (w : Word s.mem (field k j) 8 x) :
      Word (result b lo k prev id len total s).mem (field k j) 8 x := by
    have edge := l.beforeTotal j ok
    exact afterCount (lowerKeep l d w (l.pair 0 j (by decide) ok d0) (by omega))
      (l.pair 16 j (by decide) ok d16) (.inr edge)
  refine ⟨?_,fieldKeep (by decide) (by decide) (by decide) h.list.tail,?_,
    fieldKeep (by decide) (by decide) (by decide) h.list.id,?_,?_⟩
  · apply afterCount _ (l.pair 16 0) (.inr (l.beforeTotal 0))
    apply tree.keep _ (.inr (l.before 0 0))
    apply other _ (.inr (d.before 0 1)) _
    exact same ((Shape.put s.mem (Slot.pa b lo 7) 8 id).has ⟨_,h.list.head⟩) _
  · exact other (same (all.has ⟨_,h.list.length⟩) _) (.inr (l.beforeTotal 16)) _
  · exact same ((all.has ⟨_,h.list.total⟩).put _ _ _) _
  apply afterCount _ (.inl (l.before 16 1)) (.inl (l.upperAt 1))
  exact same ((room.has ⟨_,h.owned.second⟩).put _ _ _) _

theorem restoreRun (l : Layout b lo k) (d : Layout b prev k)
    (h : Ready b r s lo k prev id len total tail) :
    Early.run popPC (result b lo k prev id len total s) pop imageBank =
      some (exitPC,returnedState r (result b lo k prev id len total s)) := by
  have edit := effect (prev := prev) (id := id) (len := len) (total := total) l s
  have sp : (result b lo k prev id len total s).regs.get 2 = Insert.sp := h.sp
  exact Callee.Frame.restore popDecoded (edit.saved l d h.saved) sp
    (by rw [h.stack]; decide +kernel) (by rw [h.ret]; decide +kernel)

theorem postOf (l : Layout b lo k) (d : Layout b prev k)
    (h : Ready b r s lo k prev id len total tail)
    (sep : apart (Slot.pa b lo 0) 64 (Slot.pa b prev 1) 8) :
    Post b r s (returnedState r (result b lo k prev id len total s)) lo k prev id len total tail := by
  have restore := Callee.Frame.restored_regs 192 r (result b lo k prev id len total s).regs
  have edit := effect (prev := prev) (id := id) (len := len) (total := total) l s
  have room := updated b lo k prev id s
  have tree := linksEdit l (update b lo k prev id s).mem (Unused.cursor prev)
  have carry {j : Nat} {v : PAddr} (hj : j < 8) (w : Word (installed b lo k prev id s).mem
      (Slot.pa b lo j) 8 v) : Word (result b lo k prev id len total s).mem (Slot.pa b lo j) 8 v :=
    afterCount w (.inl (l.before 16 j (by decide) hj)) (.inl (l.upperAt j hj))
  have saved {j : Nat} {v : PAddr} (low : 2 ≤ j) (high : j < 7)
      (w : Word s.mem (Slot.pa b lo j) 8 v) :
      Word (result b lo k prev id len total s).mem (Slot.pa b lo j) 8 v := by
    have pos := l.position j (by omega)
    apply carry (by omega)
    apply installedKeep l w (l.cells 7 j (by decide) (by omega) (by omega))
      (.inl (l.before 0 j (by decide) (by omega))) _ (.inl (by omega))
    unfold apart at sep ⊢
    omega
  refine ⟨restore,(restore 2 (by decide)).trans h.stack,h.gp,fun hit => edit.has (h.space hit),
    occupied l d h,?_,?_,saved (by decide) (by decide) h.owned.order,?_,
    saved (by decide) (by decide) h.owned.ref,saved (by decide) (by decide) h.owned.vtable,edit⟩
  · apply carry (by decide)
    exact other (same (room.has ⟨_,h.owned.first⟩) _) (l.cells 1 0) _
  · apply afterCount _ (.inl (d.before 16 1)) (.inl (d.upperAt 1))
    apply tree.keep _ (by unfold apart at sep ⊢; omega)
    exact same (((show Has s.mem (Slot.pa b prev 1) 8 from ⟨_,h.list.prev⟩).put _ _ _).put _ _ _) _
  have pos := l.position 7
  apply carry (by decide)
  apply tree.keep _ (.inl (by omega))
  apply other _ (by unfold apart at sep ⊢; omega) _
  exact other (same ⟨_,h.owned.tag⟩ id) (.inl (l.before 0 7)) _

end M0.Runtime.FrameAllocator.PushFront.More
