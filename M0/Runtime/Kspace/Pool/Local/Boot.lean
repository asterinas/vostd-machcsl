import M0.Runtime.Kspace.Pool.Local.Spec
import M0.Runtime.Kspace.Cache.Seed
import M0.Code.PoolImage

/-! Specialize the two-pool model to the active hart. The linker
layout proves the geometry once, and all 73 initial words come
from the ELF's checked CPU-local template. -/
namespace M0.Runtime.Kspace.Pool.Local
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open FrameAllocator.Lists (Model)
open FrameAllocator.Insertion (Table totalPA field offsets)
open Cache (poolWordPA)
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 2100000

def primary := KA.localPool + 8

private theorem cell (i : Nat) (small : i < 18) (off : PAddr) (ok : off ∈ offsets) :
    legal (Insertion.bucketVA primary i + off) 8 imageBank = true ∧
    (field primary i off).toNat = (Insertion.header primary i).toNat + off.toNat ∧
    ∃ j : Fin 73, field primary i off = poolWordPA j := by
  have all : ∀ k : Fin 18, ∀ j : Fin 4,
      let x := BitVec.ofNat 64 (8*j.val)
      legal (Insertion.bucketVA primary k.val + x) 8 imageBank = true ∧
      (field primary k.val x).toNat = (Insertion.header primary k.val).toNat + x.toNat ∧
      field primary k.val x = poolWordPA ⟨4*k.val+j.val,by clear small ok i off; omega⟩ := by decide +kernel
  have atIndex (j : Fin 4) := (all ⟨i,small⟩ j)
  simp only [offsets,List.mem_cons,List.not_mem_nil,or_false] at ok
  rcases ok with rfl | rfl | rfl | rfl
  · exact ⟨(atIndex 0).1,(atIndex 0).2.1,_,(atIndex 0).2.2⟩
  · exact ⟨(atIndex 1).1,(atIndex 1).2.1,_,(atIndex 1).2.2⟩
  · exact ⟨(atIndex 2).1,(atIndex 2).2.1,_,(atIndex 2).2.2⟩
  exact ⟨(atIndex 3).1,(atIndex 3).2.1,_,(atIndex 3).2.2⟩

theorem table : Table primary 18 := by
  refine ⟨by decide,fun i h off ok => (cell i h off ok).1,by decide +kernel,?_,
    fun i h off ok => (cell i h off ok).2.1,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel⟩
  intro i small
  exact (by decide +kernel : ∀ j : Fin 18, (Insertion.header primary j.val).toNat =
    (physical primary).toNat + 32 * j.val) ⟨i,small⟩

theorem initial {b : BootConfig} {m : Memory} {g : Model} (old : Stock.Stored b m g)
    (zero : Cache.LocalEmpty m) : Stored b m primary g (empty g.source) := by
  apply Stored.initial old
  · intro i h off ok
    obtain ⟨j,eq⟩ := (cell i h off ok).2.2
    rw [eq]
    exact zero j
  exact zero 72

end M0.Runtime.Kspace.Pool.Local
