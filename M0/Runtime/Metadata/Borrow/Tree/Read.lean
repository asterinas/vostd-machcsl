import M0.Runtime.Metadata.Borrow.Tree.Layer

/-! Borrow a physical PTE for a load and give it back unchanged.
The read closes to exactly the model which was opened. -/
namespace M0.Runtime.Metadata.Borrow.Tree
open MachCSL Allocation
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 32768
set_option maxHeartbeats 750000

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

theorem markedRead (value : PAddr) :
    Traversal.marked (GF := GF) 448 value ⊢
      bytesPointsTo Lookup.rootPA 8 (DFrac.own 1) value ∗ (bytesPointsTo Lookup.rootPA 8 (DFrac.own 1) value -∗ Traversal.marked 448 value) := by
  let f := Captured.setWord Skip.empty (448-257) value
  have cut := Traversal.rootSlotAt (GF := GF) f (i := 448) (by decide) (by decide)
  have same : Captured.setWord f (448-257) value = f := Captured.setWord_same f _
  rw [show wordAt KA.rootPageTable 448 = Lookup.rootPA from rfl,
    show f (448-257) = value from rfl] at cut
  apply cut.trans
  iintro ⟨Hp,Hclose⟩
  isplitl [Hp]
  · iexact Hp
  iintro Hp
  rw [show Traversal.marked (GF := GF) 448 value =
    Traversal.ranges (Captured.setWord f (448-257) value) by rw [same]; rfl]
  iapply Hclose
  iexact Hp

theorem rootReadAt (m : Model) :
    own (GF := GF) m ⊢ bytesPointsTo Lookup.rootPA 8 (DFrac.own 1) (pointer m) ∗
      (bytesPointsTo Lookup.rootPA 8 (DFrac.own 1) (pointer m) -∗ own m) := by
  unfold own
  iintro ⟨Hroot,Htree⟩
  icases markedRead (pointer m) $$ Hroot with ⟨Hp,Hclose⟩
  isplitl [Hp]
  · iexact Hp
  iintro Hp
  iframe Htree
  iapply Hclose
  iexact Hp

theorem rootRead (t : Top) :
    own (GF := GF) (some t) ⊢ bytesPointsTo Lookup.rootPA 8 (DFrac.own 1) (Encode.encoded t.page 0) ∗
      (bytesPointsTo Lookup.rootPA 8 (DFrac.own 1) (Encode.encoded t.page 0) -∗ own (some t)) :=
  rootReadAt (some t)

private theorem upperRead {α : Type} (describe : Table α → IProp GF) (t : Branch α)
    {i : Nat} (hi : i < 512) :
    upper describe t ⊢ bytesPointsTo (wordAt t.page i) 8 (DFrac.own 1) (pointer (t.get i)) ∗
      (bytesPointsTo (wordAt t.page i) 8 (DFrac.own 1) (pointer (t.get i)) -∗ upper describe t) := by
  apply (upperSlot describe t hi).trans
  unfold link slot
  iintro ⟨⟨Hp,Hchild⟩,Hclose⟩
  iframe Hp
  iintro Hp
  ispecialize Hclose $$ %(t.get i)
  rw [Table.same]
  iapply Hclose
  iframe Hp Hchild

theorem middleRead (t : Top) (va : PAddr) :
    own (GF := GF) (some t) ⊢
      bytesPointsTo (Descend.address t.page va .root) 8 (DFrac.own 1) (pointer (t.get (index3 va))) ∗
      (bytesPointsTo (Descend.address t.page va .root) 8 (DFrac.own 1) (pointer (t.get (index3 va)))
        -∗ own (some t)) := by
  simp only [Descend.word,Descend.shift,index3,own,child,topPage]
  iintro ⟨Hroot,Ht⟩
  icases upperRead middlePage t (Captured.slotBound va 27) $$ Ht with ⟨Hp,Hclose⟩
  iframe Hp
  iintro Hp
  iframe Hroot
  iapply Hclose
  iexact Hp

theorem lastRead (t : Top) (m : Middle) (va : PAddr) :
    own (GF := GF) (putMiddle t va (some m)) ⊢
      bytesPointsTo (Descend.address m.page va .middle) 8 (DFrac.own 1) (pointer (m.get (index2 va))) ∗
      (bytesPointsTo (Descend.address m.page va .middle) 8 (DFrac.own 1) (pointer (m.get (index2 va)))
        -∗ own (putMiddle t va (some m))) := by
  have view := focusMiddle (GF := GF) (va := va) (t.get_store (index3 va) (some m))
  simp only [Table.replace] at view
  apply view.trans
  simp only [Descend.word,Descend.shift,index2,putMiddle,middlePage]
  iintro ⟨Hm,Hparent⟩
  icases upperRead leafPage m (Captured.slotBound va 18) $$ Hm with ⟨Hp,Hclose⟩
  iframe Hp
  iintro Hp
  iapply Hparent
  · ipureintro
    rfl
  iapply Hclose
  iexact Hp

theorem leafRead (t : Top) (m : Middle) (f : Leaf) (va : PAddr) :
    own (GF := GF) (putLeaf t m va (some f)) ⊢
      bytesPointsTo (Descend.address f.page va .last) 8 (DFrac.own 1) (f.get (index1 va)) ∗
      (bytesPointsTo (Descend.address f.page va .last) 8 (DFrac.own 1) (f.get (index1 va))
        -∗ own (putLeaf t m va (some f))) := by
  apply (writeAfter t m f va).trans
  iintro ⟨Hp,Hclose⟩
  iframe Hp
  iintro Hp
  rw [show putLeaf t m va (some f) = putValue t m f va (f.get (index1 va)) by
    rw [putValue,Table.same]]
  iapply Hclose
  iexact Hp

end M0.Runtime.Metadata.Borrow.Tree
