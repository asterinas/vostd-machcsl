import M0.Runtime.Kspace.Cache.Batch.Spec
import M0.Runtime.FrameAllocator.Lists.Coverage
import M0.Runtime.Kspace.Pool.Split.Interior

/-! In a successful refill the caller receives the first page and
slots 0 through 6 hold the other pages in reverse address order.
The partition includes every byte up to the exclusive block end. -/
namespace M0.Runtime.Kspace.Cache.Batch
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open FrameAllocator.Lists (Block)
open Pool.Split (Interior)

set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

/-- The immediate result is indexed by none and a cached page by its slot. -/
def page (a : PAddr) : Option (Fin 7) → PAddr
  | none => a
  | some i => value a i

def index : Option (Fin 7) → Nat
  | none => 0
  | some i => 7 - i.val

theorem index_lt (i) : index i < 8 := by
  cases i <;> simp only [index] <;> omega

theorem index_inj {i j} (eq : index i = index j) : i = j := by
  cases i <;> cases j <;> simp only [index,Option.some.injEq] at eq ⊢ <;> first | rfl | omega

theorem index_exists {n : Nat} (lt : n < 8) : ∃ i, index i = n := by
  by_cases zero : n = 0
  · exact ⟨none,zero.symm⟩
  exact ⟨some ⟨7-n,by omega⟩,by simp only [index]; omega⟩

variable {b : BootConfig} {a : PAddr} {m : Memory} {pos : Nat} {i j : Option (Fin 7)}

theorem page_nat (h : Pool.Split.Block b a 3) (i) :
    (page a i).toNat = a.toNat + 4096 * index i := by
  cases i with
  | none => simp [page,index]
  | some i =>
    have top : a.toNat + 32768 ≤ b.limit.toNat := h.stop
    simp only [page,index,value,BitVec.toNat_add,BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega),Nat.add_comm]

theorem pageBlock (h : Pool.Split.Block b a 3) (i) :
    Pool.Split.Block b (page a i) 0 := by
  have top : a.toNat + 32768 ≤ b.limit.toNat := h.stop
  have lo := h.frame.lower
  have lt := index_lt i
  have eq := page_nat h i
  have aligned : (page a i).toNat % 4096 = 0 := by
    rw [eq,Nat.add_mul_mod_self_left]
    exact (h.smaller (i := 0) (by decide)).aligned
  refine ⟨⟨?_,?_,aligned⟩,aligned,?_⟩
  · rw [BitVec.le_def] at lo ⊢; omega
  · rw [BitVec.lt_def]; omega
  change (page a i).toNat + 4096 ≤ _
  omega

theorem cell (h : Interior b m a 3) (i : Fin 7) : Slot.Cell b m (value a i) := by
  have eq : (value a i).toNat = a.toNat + 4096 * (7 - i.val) := page_nat h.toBlock (some i)
  refine h.free (pageBlock h.toBlock (some i)).frame (by omega) ?_
  change (value a i).toNat < a.toNat + 32768
  omega

theorem partition (h : Pool.Split.Block b a 3) (pos : Nat) :
    (Block.mk a 3).contains pos ↔ ∃ i, (Block.mk (page a i) 0).contains pos := by
  simp only [Block.contains,Block.stop,show Buddy.chunkBytes 3 = 32768 from rfl,
    show Buddy.chunkBytes 0 = 4096 from rfl]
  constructor
  · intro inside
    obtain ⟨i,eq⟩ := index_exists (n := (pos-a.toNat)/4096) (by omega)
    exact ⟨i,by rw [page_nat h i,eq]; omega⟩
  rintro ⟨i,inside⟩
  rw [page_nat h i] at inside
  have := index_lt i
  omega

theorem unique (h : Pool.Split.Block b a 3)
    (left : (Block.mk (page a i) 0).contains pos)
    (right : (Block.mk (page a j) 0).contains pos) : i = j := by
  apply index_inj
  simp only [Block.contains,Block.stop,page_nat h,show Buddy.chunkBytes 0 = 4096 from rfl]
    at left right
  omega

end M0.Runtime.Kspace.Cache.Batch
