import M0.Runtime.FrameAllocator.PushFront.Layout

/-! Common return interface for insertion into vacant and occupied
lists. The splitter needs the restored ABI state and the total. Its
stack and constants lie outside every descriptor and list update. -/
namespace M0.Runtime.FrameAllocator.PushChunk
open MachCSL M0.Early Metadata Metadata.Borrow Allocation
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 1300000

structure Restored (s t : State) : Prop where
  regs : ∀ i ∈ [1,2,8,9,18,19,20,21,22,23,24,25,26,27], t.regs.get i = s.regs.get i
  sp : t.regs.get 2 = Add.sp
  gp : t.regs.get 3 = KA.cpuLocal

structure Returned (s t : State) (amount : PAddr) : Prop extends Restored s t where
  space : Walk.StackSpace t.mem
  shape : Shape s.mem t.mem
  count : Word t.mem PushFront.totalPA 8 amount
  preserve : ∀ {a n x}, Word s.mem a n x → apart (physical (Insert.sp+88)) 104 a n →
    apart (physical Insert.dst) 16 a n → apart ListId.counter 8 a n →
    apart buddyListsPA buddyListBytes a n → a.toNat+n ≤ Input.Tail.apPA.toNat → Word t.mem a n x

variable {s t : State} {amount : PAddr} {k : Nat}

theorem poolApart {a n} (small : k < 32) (pool : apart buddyListsPA buddyListBytes a n) :
    apart (PushFront.slot k) 32 a n ∧ apart PushFront.totalPA 8 a n := by
  obtain ⟨lo,hi⟩ := PushFront.lower small
  have endAt : PushFront.totalPA.toNat + 8 = buddyListsPA.toNat + buddyListBytes := by decide +kernel
  unfold apart at *
  omega

theorem orderApart {j : Nat} {off : PAddr} (small : k < 32) (other : j < 32)
    (diff : k ≠ j)
    (pos : (PushFront.slot j).toNat ≤ (PushFront.field j off).toNat ∧
      (PushFront.field j off).toNat + 8 ≤ (PushFront.slot j).toNat + 32) :
    apart (PushFront.slot k) 32 (PushFront.field j off) 8 := by
  have base : ∀ i : Fin 32, (PushFront.slot i.val).toNat =
      buddyListsPA.toNat + i.val * 32 := by decide +kernel
  have first : (PushFront.slot k).toNat = buddyListsPA.toNat + k*32 := base ⟨k,small⟩
  have second : (PushFront.slot j).toNat = buddyListsPA.toNat + j*32 := base ⟨j,other⟩
  unfold apart
  omega

namespace Returned
variable (h : Returned s t amount)
include h

theorem keep {a n x} (old : Word s.mem a n x)
    (save : apart (physical (Insert.sp+88)) 104 a n := by decide +kernel)
    (scratch : apart (physical Insert.dst) 16 a n := by decide +kernel)
    (counter : apart ListId.counter 8 a n := by decide +kernel)
    (pool : apart buddyListsPA buddyListBytes a n := by decide +kernel)
    (below : a.toNat+n ≤ Input.Tail.apPA.toNat := by decide +kernel) : Word t.mem a n x :=
  h.preserve old save scratch counter pool below

theorem locked (old : Word s.mem buddyLockPA 4 1) : Word t.mem buddyLockPA 4 1 :=
  h.keep old

theorem early {a n x} (old : Word s.mem a n x)
    (save : apart (physical (Insert.sp+88)) 104 a n := by decide +kernel)
    (scratch : apart (physical Insert.dst) 16 a n := by decide +kernel)
    (bound : a.toNat+n ≤ ListId.counter.toNat := by decide +kernel) : Word t.mem a n x :=
  h.keep old save scratch (.inr bound) (.inr (Nat.le_trans bound (by decide +kernel)))
    (Nat.le_trans bound (by decide +kernel))

theorem ro {img : Image} (old : ReadOnly img s.mem) : ReadOnly img t.mem := by
  intro a n covered
  have span : initRoPA.toNat ≤ a.toNat ∧ a.toNat+n ≤ initRoPA.toNat + initRoSize :=
    View.inside_iff.mpr covered
  exact h.early (old covered) (.inl (Nat.le_trans (by decide +kernel) span.1))
    (.inl (Nat.le_trans (by decide +kernel) span.1)) (Nat.le_trans span.2 (by decide +kernel))

theorem saved {r : RegMap} (old : Callee.Saved Add.sp r s.mem) : Callee.Saved Add.sp r t.mem := by
  have clear : Callee.slots.all (fun c =>
      let a := physical (Add.sp+c.2.signExtend 64)
      decide (apart (physical (Insert.sp+88)) 104 a 8 ∧ apart (physical Insert.dst) 16 a 8 ∧
        a.toNat+8 ≤ ListId.counter.toNat)) = true := by decide +kernel
  intro item mem
  have w := old item mem
  obtain ⟨save,scratch,bound⟩ := of_decide_eq_true (List.all_eq_true.mp clear _ mem)
  exact ⟨w.1,h.early w.2 save scratch bound⟩

end Returned
end M0.Runtime.FrameAllocator.PushChunk
