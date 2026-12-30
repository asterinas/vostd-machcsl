import M0.Runtime.Kspace.Pool.Divide.Spec
import M0.Runtime.Kspace.Pool.Split.Prepare

/-! A scratch write below the read-only area cannot reach either
buddy table or any tracked frame descriptors. -/
namespace M0.Runtime.Kspace.Pool.Divide
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open FrameAllocator.Lists (Model)
open Split (copyOwned)
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 1400000

variable {b : BootConfig} {m n : Memory} {a base : PAddr} {cap req k : Nat} {model : Model}

theorem Data.stack (h : Data b m a req k model base cap) (p : Plan b)
    {v length} (edit : Writes m n v length) (low : v.toNat + length ≤ initRoPA.toNat) :
    Data b n a req k model base cap := by
  have early {q size x} (old : Word m q size x)
      (ok : initRoPA.toNat ≤ q.toNat := by decide +kernel) : Word n q size x :=
    edit.keep old (.inl (Nat.le_trans low ok))
  have copy {u} (f : Slot.Frame b u) : Lists.Copy b m n u :=
    Lists.Copy.via p f edit (Nat.le_trans low (by decide +kernel))
  have lists := h.stored
  refine ⟨⟨h.interior.toBlock,?_⟩,copyOwned (copy h.interior.frame) h.owned,
    lists.transport (Nat.le_refl _) (early lists.source) (early lists.amount
      (by rw [h.table.last]; exact Nat.le_trans h.table.above (Nat.le_add_right _ _))) ?_
      (fun _ _ frame => copy frame),
    h.table,h.track,⟨early h.pub.beginAt,early h.pub.endAt⟩,fun ok => edit.has (h.space ok),
    h.small,h.skipped,h.room⟩
  · intro u frame lt top
    exact Lists.Copy.cell (copy frame) (h.interior.free frame lt top)
  intro j hj off x w ok
  exact early w (Nat.le_trans h.table.above (h.table.bounds hj _ ok).1)

theorem stepVA {i : Nat} (base : PAddr) (small : i+1 < 32) :
    Insertion.bucketVA base (i+1) + (-32) = Insertion.bucketVA base i := by
  unfold Insertion.bucketVA
  rw [BitVec.add_assoc]
  exact congrArg (base + ·) ((by decide +kernel : ∀ n : Fin 31,
    (BitVec.ofNat 64 (n.val+1) <<< 5) + (-32) = (BitVec.ofNat 64 n.val <<< 5)) ⟨i,by omega⟩)

end M0.Runtime.Kspace.Pool.Divide
