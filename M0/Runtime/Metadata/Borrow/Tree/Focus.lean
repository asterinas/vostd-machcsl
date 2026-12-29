import M0.Runtime.Metadata.Borrow.Tree.Open

/-! Descend through a live pointer without changing it. The borrower
may replace all entries of the selected child, provided the child stays
on the same physical page. -/
namespace M0.Runtime.Metadata.Borrow.Tree
open MachCSL Allocation
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 32768
set_option maxHeartbeats 800000

variable {α : Type} [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

theorem focus (describe : Table α → IProp GF) {t : Branch α} {u : Table α} {i : Nat}
    (hi : i < 512) (hit : t.get i = some u) :
    upper describe t ⊢ describe u ∗ (∀ v : Table α, ⌜v.page = u.page⌝ -∗
      describe v -∗ upper describe (t.store i (some v))) := by
  have view := upperSlot describe t hi
  rw [hit] at view
  simp only [link,pointer,child] at view
  apply view.trans
  iintro ⟨⟨Hpte,Hu⟩,Hclose⟩
  iframe Hu
  iintro %v %eq Hv
  iapply Hclose
  dsimp only
  rw [eq]
  iframe Hpte Hv

variable {t : Top} {m : Middle} {f : Leaf} {va : PAddr}

theorem focusMiddle (hit : t.get (index3 va) = some m) :
    own (GF := GF) (some t) ⊢ middlePage m ∗ (∀ v : Middle, ⌜v.page = m.page⌝ -∗
      middlePage v -∗ own (some (t.store (index3 va) (some v)))) := by
  have view : topPage (GF := GF) t ⊢ middlePage m ∗ (∀ v : Middle, ⌜v.page = m.page⌝ -∗
      middlePage v -∗ topPage (t.store (index3 va) (some v))) :=
    focus middlePage (Captured.slotBound va 27) hit
  simp only [own,pointer,child,show ∀ v : Middle,
    (t.store (index3 va) (some v)).page = t.page from fun _ => rfl]
  iintro ⟨Hroot,Ht⟩
  icases view $$ Ht with ⟨Hm,Hrest⟩
  iframe Hm
  iintro %v %eq Hv
  iframe Hroot
  iapply Hrest
  · ipureintro
    exact eq
  iexact Hv

theorem focusLeaf (hit : t.get (index3 va) = some m) (childHit : m.get (index2 va) = some f) :
    own (GF := GF) (some t) ⊢ leafPage f ∗ (∀ v : Leaf, ⌜v.page = f.page⌝ -∗
      leafPage v -∗ own (some (t.store (index3 va)
        (some (m.store (index2 va) (some v)))))) := by
  have view : middlePage (GF := GF) m ⊢ leafPage f ∗ (∀ v : Leaf, ⌜v.page = f.page⌝ -∗
      leafPage v -∗ middlePage (m.store (index2 va) (some v))) :=
    focus leafPage (Captured.slotBound va 18) childHit
  apply (focusMiddle hit).trans
  iintro ⟨Hm,Hparent⟩
  icases view $$ Hm with ⟨Hf,Hrest⟩
  iframe Hf
  iintro %v %eq Hv
  iapply Hparent
  · ipureintro
    rfl
  iapply Hrest
  · ipureintro
    exact eq
  iexact Hv

end M0.Runtime.Metadata.Borrow.Tree
