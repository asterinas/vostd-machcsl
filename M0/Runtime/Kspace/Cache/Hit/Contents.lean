import M0.Runtime.Kspace.Cache.Hit.Proof
import M0.Runtime.Kspace.Cache.Restore.Link

/-! The return from a batch allocation gives a concrete instance
of the general cache contents. After each hit the shortened sequence
is immediately suitable for the next call. -/
namespace M0.Runtime.Kspace.Cache.Hit
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 1500000

variable {r : RegMap} {s t : State} {m : Memory} {a old : PAddr}
  {xs : List PAddr} {hit : Bool}

def Contents.index (contents : Contents m (xs ++ [a])) : Fin 12 :=
  ⟨xs.length,by have bound := contents.bound; simp only [List.length_append,List.length_singleton] at bound; omega⟩

theorem Contents.ready (contents : Contents s.mem (xs ++ [a])) (caller : Caller r s old) :
    Ready r s contents.index a old := by
  refine ⟨caller,contents.borrow,?_,?_⟩
  · have count := contents.count
    rw [List.length_append,List.length_singleton] at count
    exact count
  have slot := contents.slot xs.length (by simp)
  rw [List.getElem_concat_length rfl] at slot
  exact slot

theorem Contents.pop (contents : Contents s.mem (xs ++ [a]))
    (hit : Post r s t contents.index a old) : Contents t.mem xs := by
  have cap : xs.length < 12 := contents.index.isLt
  refine ⟨by omega,hit.borrow,hit.size,?_⟩
  intro j lt
  have word := contents.slot j (by simp; omega)
  rw [List.getElem_append_left lt] at word
  exact hit.keep word (slots ⟨j,by omega⟩)

def InCache (q : PAddr) : Prop :=
  (physical KA.frameCache).toNat ≤ q.toNat ∧ q.toNat + 8 ≤ (physical KA.frameCache).toNat + 112

instance (q : PAddr) : Decidable (InCache q) := by unfold InCache; infer_instance

theorem Contents.keep {u : Memory} (contents : Contents m xs)
    (preserved : ∀ {q v}, Word m q 8 v → InCache q → Word u q 8 v) :
    Contents u xs := by
  refine ⟨contents.bound,preserved contents.borrow (by decide +kernel),
    preserved contents.count (by decide +kernel),?_⟩
  have ok : ∀ i : Fin 12, InCache (page i.val) := by decide +kernel
  intro j lt
  exact preserved (contents.slot j lt) (ok ⟨j,Nat.lt_of_lt_of_le lt contents.bound⟩)

def value (a : PAddr) (j : Nat) := BitVec.ofNat 64 (4096 * (7-j)) + a
def batch (a : PAddr) (n : Nat) := (List.range n).map (value a)

theorem batch_succ (a : PAddr) (n : Nat) :
    batch a (n+1) = batch a n ++ [value a n] := by
  simp only [batch,List.range_succ,List.map_append,List.map_cons,List.map_nil]

theorem ofBatch (done : Complete.Post r s t a old hit) :
    Contents t.mem (batch a (if hit then 7 else 0)) := by
  refine ⟨by simp only [batch,List.length_map,List.length_range]; split <;> decide,done.borrow,?_,?_⟩
  · cases hit <;> exact done.size
  intro j lt
  simp only [batch,List.length_map,List.length_range] at lt
  have yes : hit = true := by
    cases hit
    · exact False.elim (Nat.not_lt_zero _ lt)
    rfl
  rw [ite_eq_left yes] at lt
  simp only [batch,List.getElem_map,List.getElem_range]
  exact done.slots yes ⟨j,lt⟩

end M0.Runtime.Kspace.Cache.Hit
