import M0.Runtime.Kspace.Table.Cached.Sequence

/-! Derive the concrete allocation order and memory ownership of the
seven remaining pages of a successful order-three refill. -/
namespace M0.Runtime.Kspace.Table.Cached
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)
set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {img : Image} {b : BootConfig} {s t u v w : State} {r : FreeRAM} {xs : List PAddr}
    {a z old : PAddr} {x : BitVec 32} {m n : Memory} {d : Nat}
open Iris.BI Iris.ProofMode
variable {root : PAddr} {real : BootImage} {l : BitVec 8} {used : List PAddr} {i : Nat}

def pending (a : PAddr) := (Cache.Hit.batch a 7).reverse

def initial (r : FreeRAM) (a old : PAddr) : Inventory :=
  ⟨r.takeRange a 4096,pending a,[],old⟩

theorem length (a : PAddr) : (pending a).length = 7 := by
  simp [pending,Cache.Hit.batch]

theorem separated (frame : Pool.Split.Block b a 3) : Disjoint (pending a) := by
  apply List.pairwise_reverse.mpr
  apply List.pairwise_map.mpr
  apply List.nodup_range.imp_of_mem
  intro i j hi hj diff
  have ii := List.mem_range.mp hi
  have jj := List.mem_range.mp hj
  have val (n : Nat) (hn : n < 7) : (Cache.Hit.value a n).toNat = a.toNat + 4096 * (7-n) :=
    Cache.Batch.page_nat frame (some ⟨n,hn⟩)
  change apart (Cache.Hit.value a j) 4096 (Cache.Hit.value a i) 4096
  unfold apart
  rw [val i ii,val j jj]
  omega

theorem batchPage (frame : Pool.Split.Block b a 3) (mem : z ∈ a :: pending a) :
    Slot.Frame b z ∧ (Lists.Block.mk a 3).contains z.toNat := by
  rcases List.mem_cons.mp mem with rfl | mem
  · exact ⟨frame.frame,Nat.le_refl _,Lists.Block.lt ⟨z,3⟩⟩
  have member := List.mem_reverse.mp mem
  obtain ⟨lt,le⟩ := Pages.pos frame (Nat.le_refl _) member
  obtain ⟨j,_,rfl⟩ := Pages.member (Nat.le_refl _) member
  refine ⟨(Cache.Batch.pageBlock frame (some j)).frame,Nat.le_of_lt lt,?_⟩
  change _ < a.toNat + 32768
  omega

/-- A single bound on the aligned block head suffices for all eight pages. -/
theorem batchRegion (frame : Pool.Split.Block b a 3) (child : Slot.Frame b z)
    (inside : (Lists.Block.mk a 3).contains z.toNat)
    (ram : b.ram.contains z 4096) (hi : a.toNat + 4096 ≤ linearLimit) :
    Memset.Region b.ram z 4096 := by
  have addr : a.toNat % 32768 = 0 := frame.aligned
  have align := child.aligned
  have lt : z.toNat < a.toNat + 32768 := inside.2
  refine ⟨ram,?_,by omega,by decide,by decide⟩
  unfold linearLimit at hi ⊢
  omega

theorem siblings (p : Plan b) (supply : Captured.Supply b (Mapping.remaining b) r)
    (cov : Descriptor.covered b) (receipt : Refill.Receipt b t) (hit : Refill.granted b)
    (lo : Bare.entryPC.toNat ≤ (Refill.block b).toNat)
    (hi : (Refill.block b).toNat + 4096 ≤ linearLimit)
    (z : PAddr) (mem : z ∈ pending (Refill.block b)) :
    Fresh b (Refill.block b) (r.takeRange (Refill.block b) 4096) z := by
  have frame : Pool.Split.Block b (Refill.block b) 3 := (receipt.interior hit).toBlock
  have member := List.mem_reverse.mp mem
  have lt := (Pages.pos frame (Nat.le_refl _) member).1
  obtain ⟨child,inside⟩ := batchPage frame (List.mem_cons_of_mem _ mem)
  have cand := Clear.ofCoverage p supply cov child (receipt.inside _ ⟨hit,inside⟩)
  have first : (Refill.block b).toNat % 4096 = 0 := frame.frame.aligned
  have align := child.aligned
  exact ⟨ne_of_apply_ne BitVec.toNat (by omega),batchRegion frame child inside cand.ram hi,
    (cand.owned p supply (by omega)).after_range (by unfold apart; omega)⟩

end M0.Runtime.Kspace.Table.Cached
