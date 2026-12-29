import M0.Runtime.FrameAllocator.PushFront.More.Head
import M0.Runtime.FrameAllocator.PushFront.Count

/-! The tail and allocator ID stay in place. Apart from the header
and total, only the new head and the old head's backward pointer
can change. -/
namespace M0.Runtime.FrameAllocator.PushFront.More
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Metadata Metadata.Borrow Iris
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 1600000

variable {b : BootConfig} {r : RegMap} {s : State} {lo : PAddr} {k : Nat}
    {prev id len total tail : PAddr}

def result (b : BootConfig) (lo : PAddr) (k : Nat) (prev id len total : PAddr)
    (s : State) := countedAt k len total (installed b lo k prev id s)

theorem installedKeep {a n v} (l : Layout b lo k)
    (w : Word s.mem a n v) (tag : apart (Slot.pa b lo 7) 8 a n)
    (head : apart (field k 0) 8 a n) (old : apart (Slot.pa b prev 1) 8 a n)
    (both : apart (Slot.pa b lo 0) 16 a n) :
    Word (installed b lo k prev id s).mem a n v :=
  (linksEdit l _ (Unused.cursor prev)).keep
    (other (other (other w tag id) head (Unused.cursor lo)) old (Unused.cursor lo)) both

theorem effect (l : Layout b lo k) (s : State) :
    Effect b lo prev k s.mem (result b lo k prev id len total s).mem := by
  have tree := linksEdit l (update b lo k prev id s).mem (Unused.cursor prev)
  have inc := Writes.store (installed b lo k prev id s).mem (field k 16) 8 (len+1)
  have add := Writes.store (incLength k (installed b lo k prev id s).mem len)
    totalPA 8 (total+Buddy.size k)
  refine ⟨(updated b lo k prev id s).trans (tree.toShape.trans (inc.toShape.trans add.toShape)),?_⟩
  intro a n v old list amount desc prior
  apply add.keep _ amount
  apply (inc.widen (l.fieldBound 16).1 (l.fieldBound 16).2).keep _ list
  have pos := l.position 7
  have bound := l.fieldBound 0
  unfold apart at list desc
  exact installedKeep l old (by unfold apart; omega) (by unfold apart; omega)
    prior (by unfold apart; omega)

theorem Effect.saved {m n : Memory} (e : Effect b lo prev k m n)
    (l : Layout b lo k) (d : Layout b prev k)
    (old : Callee.Frame.Saved 192 Insert.sp r m) : Callee.Frame.Saved 192 Insert.sp r n := by
  have counter := l.counter
  have edge := l.below
  have high := l.upper
  have above := d.upperAt 1
  apply savedBelow _ old
  intro a v w lo
  exact e.keep w (.inr (by omega)) (.inr (by omega)) (.inr (by omega)) (.inr (by omega))

theorem lowerKeep {a n v} (l : Layout b lo k) (d : Layout b prev k)
    (w : Word s.mem a n v) (head : apart (field k 0) 8 a n)
    (low : a.toNat+n ≤ totalPA.toNat+8) :
    Word (installed b lo k prev id s).mem a n v :=
  installedKeep l w (.inr (Nat.le_trans low (l.upperAt 7))) head
    (.inr (Nat.le_trans low (d.upperAt 1))) (.inr (Nat.le_trans low l.upper))

theorem countRun (l : Layout b lo k) (d : Layout b prev k)
    (h : Ready b r s lo k prev id len total tail) :
    Early.run countPC (installed b lo k prev id s) count imageBank =
      some (popPC,result b lo k prev id len total s) := by
  have below := l.beforeTotal 16
  exact countAt (t := installed b lo k prev id s) (k := k) rfl h.set h.size
    ⟨Buddy.legalVA h.small 16,lowerKeep (a := field k 16) l d h.list.length (l.pair 0 16) (by omega)⟩
    ⟨by decide +kernel,lowerKeep l d h.list.total (.inl (l.beforeTotal 0)) (Nat.le_refl _)⟩

end M0.Runtime.FrameAllocator.PushFront.More
