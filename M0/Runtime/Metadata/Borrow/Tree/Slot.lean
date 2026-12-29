import M0.Runtime.Metadata.Borrow.Tree.Spec

/-! Borrow one link together with the subtree it owns. Replacing the
link returns all the siblings unchanged. The lower-level leaf rule
handles a single descriptor PTE. -/
namespace M0.Runtime.Metadata.Borrow.Tree
open MachCSL M0.Early Allocation
open Rust.PostFdt (words)
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 32768
set_option maxHeartbeats 1000000

variable {α : Type}

private theorem updateEntries (t : Branch α) (i : Nat) (x : Option (Table α)) :
    entries (t.store i x) = Captured.setWord (entries t) i (pointer x) := by
  funext j
  by_cases hit : j = i
  · simp [entries,Captured.setWord,hit]
  simp only [entries,Captured.setWord,Table.get_other t x hit,ite_eq_right hit]

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def slot (a v : PAddr) : IProp GF := bytesPointsTo a 8 (DFrac.own 1) v

def link (describe : Table α → IProp GF) (a : PAddr) (x : Option (Table α)) : IProp GF :=
  iprop(slot a (pointer x) ∗ child describe x)

theorem linkNone (describe : Table α → IProp GF) (a : PAddr) :
    link describe a none ⊣⊢ slot a 0 :=
  sep_emp

theorem emptyPage (describe : Table α → IProp GF) (a : PAddr) :
    upper describe (empty a) ⊣⊢ words a 512 (fun _ => 0) :=
  (sep_congr_right BigSepL.bigSepL_emp).trans sep_emp

theorem emptyTree : own (GF := GF) none ⊣⊢ Traversal.ranges := by
  rw [own,pointer,Traversal.marked_zero]
  exact sep_emp

omit [Board] [CurCtx] in
private theorem children (describe : Table α → IProp GF) (t : Branch α) {i n : Nat}
    (hi : i < n) :
    ([∗list] j ∈ List.range n, child describe (t.get j)) ⊢
      child describe (t.get i) ∗
        (∀ x : Option (Table α), child describe x -∗
          [∗list] j ∈ List.range n, child describe ((t.store i x).get j)) := by
  let localPart := fun u : Branch α =>
    iprop% [∗list] k ↦ j ∈ List.range n, if k = i then emp else child describe (u.get j)
  let full := fun u : Branch α => iprop% [∗list] j ∈ List.range n, child describe (u.get j)
  have split (u : Branch α) : full u ⊣⊢ iprop(child describe (u.get i) ∗ localPart u) :=
    BigSepL.bigSepL_delete_cond (Φ := fun _ j => child describe (u.get j))
      (List.getElem?_range hi)
  have same (x : Option (Table α)) : localPart t ⊢ localPart (t.store i x) := by
    apply BigSepL.bigSepL_mono
    intro k j hk
    obtain ⟨hlt,rfl⟩ := List.getElem?_eq_some_iff.mp hk
    rw [List.getElem_range hlt]
    by_cases eq : k = i
    · rw [ite_eq_left eq,ite_eq_left eq]
    rw [Table.get_other t x eq]
  apply (split t).1.trans
  iintro ⟨He,Hrest⟩
  iframe He
  iintro %x Hx
  iapply (split (t.store i x)).2
  rw [Table.get_store]
  iframe Hx
  iapply same x $$ Hrest

theorem upperSlot (describe : Table α → IProp GF) (t : Branch α) {i : Nat} (hi : i < 512) :
    upper describe t ⊢ link describe (wordAt t.page i) (t.get i) ∗
      (∀ x : Option (Table α), link describe (wordAt t.page i) x -∗
        upper describe (t.store i x)) := by
  unfold upper link slot
  iintro ⟨Hwords,Hchildren⟩
  icases Captured.tableSlot t.page (entries t) hi $$ Hwords with ⟨Hw,Hclose⟩
  icases children describe t hi $$ Hchildren with ⟨Hchild,Hrest⟩
  isplitl [Hw Hchild]
  · unfold entries
    iframe Hw Hchild
  iintro %x ⟨Hx,Hnew⟩
  rw [updateEntries,show (t.store i x).page = t.page from rfl]
  isplitl [Hx Hclose]
  · iapply Hclose
    iframe Hx
  iapply Hrest
  iframe Hnew

theorem leafSlot (t : Leaf) {i : Nat} (hi : i < 512) :
    leafPage (GF := GF) t ⊢ slot (wordAt t.page i) (t.get i) ∗
      (∀ x : PAddr, slot (wordAt t.page i) x -∗ leafPage (t.store i x)) :=
  Captured.tableSlot t.page t.get hi

end M0.Runtime.Metadata.Borrow.Tree
