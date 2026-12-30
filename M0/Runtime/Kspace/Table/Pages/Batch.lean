import M0.Runtime.Kspace.Table.Pages.Spec
import M0.Runtime.Kspace.Table.Dispatch.Link

/-! The exact cache returned by the initial refill. A hit at slot
six gives page one, slot five gives page two, and so on. -/
namespace M0.Runtime.Kspace.Table
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)
set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {img : Image} {b : BootConfig} {s t u v w : State} {r : FreeRAM} {xs : List PAddr}
    {a z old : PAddr} {x : BitVec 32} {m n : Memory} {d : Nat}
namespace Pages

theorem member {k : Nat} (cap : k ≤ 7) (mem : z ∈ Cache.Hit.batch a k) :
    ∃ i : Fin 7, i.val < k ∧ z = Cache.Batch.value a i := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
  have lt := List.mem_range.mp hi
  exact ⟨⟨i,by omega⟩,lt,rfl⟩

theorem pos {k : Nat} (frame : Pool.Split.Block b a 3) (cap : k ≤ 7)
    (mem : z ∈ Cache.Hit.batch a k) : a.toNat < z.toNat ∧ z.toNat + 4096 ≤ a.toNat + 32768 := by
  obtain ⟨i,_,rfl⟩ := member cap mem
  have eq : (Cache.Batch.value a i).toNat = a.toNat + 4096 * (7 - i.val) :=
    Cache.Batch.page_nat frame (some i)
  omega

theorem headFree (frame : Pool.Split.Block b a 3) : a ∉ Cache.Hit.batch a 7 :=
  fun mem => Nat.lt_irrefl _ (pos frame (Nat.le_refl _) mem).1

theorem lastFree {k : Nat} (frame : Pool.Split.Block b a 3) (cap : k < 7) :
    Cache.Hit.value a k ∉ Cache.Hit.batch a k := by
  intro mem
  obtain ⟨i,lt,eq⟩ := member (by omega) mem
  have v : (Cache.Hit.value a k).toNat = a.toNat + 4096 * (7 - k) :=
    Cache.Batch.page_nat frame (some ⟨k,cap⟩)
  have w : (Cache.Batch.value a i).toNat = a.toNat + 4096 * (7 - i.val) :=
    Cache.Batch.page_nat frame (some i)
  rw [eq] at v
  omega

theorem ofBatch (inside : Pool.Split.Interior b m a 3)
    (funded : 7 * 4096 ≤ old.toNat) (stock : Cache.Request.Stock m (Cache.Hit.batch a 7) old)
    (bounds : Track.Published (Track.region b) m) : Pages b m (Cache.Hit.batch a 7) old := by
  refine ⟨by simpa only [Cache.Hit.batch,List.length_map,List.length_range] using funded,
    stock,bounds,?_,fun i => ⟨_,stock.contents.slot i.val (by
      simpa only [Cache.Hit.batch,List.length_map,List.length_range] using i.isLt)⟩⟩
  intro z hz
  obtain ⟨i,_,rfl⟩ := member (Nat.le_refl _) hz
  exact ⟨(Cache.Batch.pageBlock inside.toBlock (some i)).frame,Cache.Batch.cell inside i⟩

theorem returned {y} (p : Plan b) (src : Refill.Source img b v) (hit : Refill.granted b)
    (h : Refill.Returned b s u y (Refill.freeBefore b))
    (dispatch : Dispatch.Post u t (Refill.success b))
    (bounds : Track.Published (Track.region b) t.mem) :
    Pages b t.mem (Cache.Hit.batch (Refill.block b) 7) (Refill.freeAfter b) := by
  obtain ⟨_,_,_,_,out⟩ := h.trace
  obtain ⟨_,unlock,done⟩ := out.trace
  have contents := Cache.Hit.ofBatch done
  rw [unlock.result.2.1,out.client.caller.payload hit,
    ite_eq_left (show Refill.success b = true by simpa [Refill.success] using hit)] at contents
  have interior := (h.pages p hit).2
  have funds := h.receipt.available src
  rw [ite_eq_left hit] at funds
  rw [dispatch.mem] at bounds ⊢
  exact ofBatch interior (by rw [funds]; omega) ⟨contents,out.keep out.client.cpu,h.counter⟩ bounds

end Pages
end M0.Runtime.Kspace.Table
