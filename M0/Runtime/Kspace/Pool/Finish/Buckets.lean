import M0.Runtime.Kspace.Pool.Finish.Preserve
import M0.Runtime.Kspace.Pool.Stock.Table
import M0.Runtime.Kspace.Pool.Split.Interior

/-! Debit a detached block and return its descriptor to the unused
state. The other buckets and the left half's interior stay intact. -/
namespace M0.Runtime.Kspace.Pool.Finish.Post
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open FrameAllocator.Lists (Model)
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 1700000

variable {b : BootConfig} {a sp base total : PAddr} {s t : State} {req cap : Nat}
    {split : Bool} (done : Finish.Post b s t req a sp total base cap)
    (p : Plan b) (tbl : Insertion.Table base cap)
    (h : Finish.Ready b s split req a sp total base cap)
include done p tbl h

theorem buckets {m : Model} (eq : total = m.amount) (stock : Detach.Buckets b s.mem m base cap)
    (tag : Word s.mem (Slot.pa b a 7) 8 0) : Detach.Buckets b t.mem (Stock.debit m req) base cap := by
  subst total
  have sep : apart (Insertion.totalPA base cap) 8 ListId.counter 8 := by
    have bound := tbl.counter
    unfold apart Insertion.bytes at bound
    rw [apart,tbl.last]
    omega
  have counter := done.keep stock.source sep
    (.inr (Nat.le_trans (by decide +kernel) (h.frame.afterDataAt p 5 (by decide))))
    (.inl (Nat.le_trans h.layout.below (by decide +kernel)))
  refine stock.transport (Nat.le_refl _) counter done.amount ?_ ?_
  · intro j hj off x word valid
    have loc := tbl.bounds hj off valid
    exact done.early p h word
      (.inl (Nat.le_trans h.layout.below (Nat.le_trans tbl.above loc.1))) loc.2 tbl
  · intro u j hj hit frame
    exact done.unaffectedAt p h frame (fun eq => stock.absent tag j hj (eq.symm ▸ hit)) tbl

theorem interior (prior : Split.Interior b s.mem a req) : Split.Interior b t.mem a req := by
  refine ⟨prior.toBlock,?_⟩
  intro u frame lo hi
  have diff : a ≠ u := fun eq => Nat.ne_of_lt lo (congrArg BitVec.toNat eq)
  exact Lists.Copy.cell (done.unaffectedAt p h frame diff tbl) (prior.free frame lo hi)

end M0.Runtime.Kspace.Pool.Finish.Post
