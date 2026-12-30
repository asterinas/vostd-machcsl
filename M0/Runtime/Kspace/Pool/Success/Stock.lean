import M0.Runtime.Kspace.Pool.Success.Effects
import M0.Runtime.Kspace.Pool.Finish.Buckets
import M0.Runtime.Kspace.Pool.Split.Finish

/-! The detached head has tag zero before the debit. No list owns
that descriptor. The remaining lists keep their IDs and contents,
and the in-lock total decreases by exactly the requested size. -/
namespace M0.Runtime.Kspace.Pool.Success
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open FrameAllocator.Lists (Model)
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 1700000

variable {b : BootConfig} {a sp : PAddr} {s t : State} {req k : Nat} {m : Model}
    {split : Bool}

theorem amount (m : Model) (req k : Nat) (a : PAddr) :
    (result m req k a).amount = m.amount - Buddy.size req := by
  rw [result,Stock.debit,Split.amount]
  rfl

theorem bytes (small : req < 32) (budget : Buddy.chunkBytes req ≤ m.amount.toNat) :
    (result m req k a).amount.toNat + Buddy.chunkBytes req = m.amount.toNat := by
  have le : Buddy.size req ≤ m.amount := by
    rw [BitVec.le_def,Buddy.size_nat small]
    exact budget
  rw [amount,BitVec.toNat_sub_of_le le,Buddy.size_nat small,Nat.sub_add_cancel budget]

theorem debitBuckets (p : Plan b) (h : Finish.Ready b s split req a sp m.amount)
    (done : Finish.Post b s t req a sp m.amount) (stock : Stock.Buckets b s.mem m)
    (tag : Word s.mem (Slot.pa b a 7) 8 0) : Stock.Buckets b t.mem (Stock.debit m req) :=
  Stock.Buckets.ofTable (done.buckets p Detach.globalTable h rfl stock.atTable tag)

theorem debit (p : Plan b) (h : Finish.Ready b s split req a sp m.amount)
    (done : Finish.Post b s t req a sp m.amount) (stock : Stock.Stored b s.mem m)
    (tag : Word s.mem (Slot.pa b a 7) 8 0) : Stock.Stored b t.mem (Stock.debit m req) :=
  ⟨debitBuckets p h done stock.toBuckets tag,
    fun frame out => done.descriptor p h frame (stock.outside frame out)
      (by decide) (.inr (by decide))⟩

theorem interior (p : Plan b) (h : Finish.Ready b s split req a sp m.amount)
    (done : Finish.Post b s t req a sp m.amount)
    (prior : Split.Interior b s.mem a req) : Split.Interior b t.mem a req :=
  done.interior p Detach.globalTable h prior

end M0.Runtime.Kspace.Pool.Success
