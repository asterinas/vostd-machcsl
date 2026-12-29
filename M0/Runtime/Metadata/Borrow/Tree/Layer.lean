import M0.Runtime.Metadata.Borrow.Tree.Focus

/-! One open/close rule per missing level, indexed by the same physical
addresses produced by the decoded descent. These operations also apply
when there are already other mappings in the tree. -/
namespace M0.Runtime.Metadata.Borrow.Tree
open MachCSL Allocation
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 32768
set_option maxHeartbeats 1000000

theorem Table.replace {α : Type} (t : Table α) (i : Nat) (x y : α) :
    (t.store i x).store i y = t.store i y := by
  have eq : (fun j => if j = i then y else if j = i then x else t.get j) =
      (fun j => if j = i then y else t.get j) := by
    funext j
    by_cases same : j = i <;> simp [same]
  unfold store
  simp only [eq]

def putMiddle (t : Top) (va : PAddr) (x : Option Middle) : Model :=
  some (t.store (index3 va) x)

def putLeaf (t : Top) (m : Middle) (va : PAddr) (x : Option Leaf) : Model :=
  putMiddle t va (some (m.store (index2 va) x))

def putValue (t : Top) (m : Middle) (f : Leaf) (va x : PAddr) : Model :=
  putLeaf t m va (some (f.store (index1 va) x))

variable {t : Top} {m : Middle} {f : Leaf} {va : PAddr}

theorem sameMiddle (miss : t.get (index3 va) = none) :
    putMiddle t va none = some t := by
  rw [putMiddle,← miss,Table.same]

theorem sameLeaf (hit : t.get (index3 va) = some m) (miss : m.get (index2 va) = none) :
    putLeaf t m va none = some t := by
  rw [putLeaf,← miss,Table.same,putMiddle,← hit,Table.same]

theorem sameValue (hit : t.get (index3 va) = some m) (childHit : m.get (index2 va) = some f) :
    putValue t m f va (f.get (index1 va)) = some t := by
  rw [putValue,Table.same,putLeaf,← childHit,Table.same,putMiddle,← hit,Table.same]

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

theorem growMiddle (miss : t.get (index3 va) = none) :
    own (GF := GF) (some t) ⊢
      bytesPointsTo (Descend.address t.page va .root) 8 (DFrac.own 1) 0 ∗
      (∀ x : Option PAddr, material (Descend.address t.page va .root) x -∗
        own (putMiddle t va (x.map empty))) := by
  have view := childOpen (GF := GF) middlePage empty (fun _ => rfl)
    (fun a => (emptyPage leafPage a).2) t (Captured.slotBound va 27) miss
  rw [Descend.word]
  simp only [own,putMiddle,pointer,child,topPage,index3,Descend.shift,
    show ∀ v : Option Middle, (t.store (Captured.slotIndex va 27) v).page = t.page from fun _ => rfl]
  iintro ⟨Hroot,Ht⟩
  icases view $$ Ht with ⟨Hp,Hclose⟩
  iframe Hp
  iintro %x Hx
  iframe Hroot
  iapply Hclose
  iexact Hx

theorem growLast (hit : t.get (index3 va) = some m) (miss : m.get (index2 va) = none) :
    own (GF := GF) (some t) ⊢
      bytesPointsTo (Descend.address m.page va .middle) 8 (DFrac.own 1) 0 ∗
      (∀ x : Option PAddr, material (Descend.address m.page va .middle) x -∗
        own (putLeaf t m va (x.map blank))) := by
  have view := childOpen (GF := GF) leafPage blank (fun _ => rfl)
    (fun _ => .rfl) m (Captured.slotBound va 18) miss
  rw [Descend.word]
  simp only [putLeaf,putMiddle,Descend.shift,index2]
  apply (focusMiddle hit).trans
  iintro ⟨Hm,Hparent⟩
  unfold middlePage
  icases view $$ Hm with ⟨Hp,Hclose⟩
  iframe Hp
  iintro %x Hx
  iapply Hparent
  · ipureintro
    rfl
  iapply Hclose
  iexact Hx

theorem write (hit : t.get (index3 va) = some m) (childHit : m.get (index2 va) = some f) :
    own (GF := GF) (some t) ⊢
      bytesPointsTo (Descend.address f.page va .last) 8 (DFrac.own 1) (f.get (index1 va)) ∗
      (∀ x : PAddr, bytesPointsTo (Descend.address f.page va .last) 8 (DFrac.own 1) x -∗
        own (putValue t m f va x)) := by
  rw [Descend.word]
  simp only [putValue,putLeaf,putMiddle,Descend.shift,index1]
  apply (focusLeaf hit childHit).trans
  iintro ⟨Hf,Hparent⟩
  icases leafSlot f (Captured.slotBound va 9) $$ Hf with ⟨Hp,Hclose⟩
  unfold slot
  iframe Hp
  iintro %x Hx
  iapply Hparent
  · ipureintro
    rfl
  iapply Hclose
  iexact Hx

theorem growLastAfter (t : Top) (m : Middle) (va : PAddr) (miss : m.get (index2 va) = none) :
    own (GF := GF) (putMiddle t va (some m)) ⊢
      bytesPointsTo (Descend.address m.page va .middle) 8 (DFrac.own 1) 0 ∗
      (∀ x : Option PAddr, material (Descend.address m.page va .middle) x -∗
        own (putLeaf t m va (x.map blank))) := by
  have hit := t.get_store (index3 va) (some m)
  have result := growLast (GF := GF) hit miss
  simp only [putLeaf,putMiddle,Table.replace] at result
  exact result

theorem writeAfter (t : Top) (m : Middle) (f : Leaf) (va : PAddr) :
    own (GF := GF) (putLeaf t m va (some f)) ⊢
      bytesPointsTo (Descend.address f.page va .last) 8 (DFrac.own 1) (f.get (index1 va)) ∗
      (∀ x : PAddr, bytesPointsTo (Descend.address f.page va .last) 8 (DFrac.own 1) x -∗
        own (putValue t m f va x)) := by
  have childHit := m.get_store (index2 va) (some f)
  have hit := t.get_store (index3 va) (some (m.store (index2 va) (some f)))
  have result := write (GF := GF) hit childHit
  simp only [putValue,putLeaf,putMiddle,Table.replace] at result
  exact result

end M0.Runtime.Metadata.Borrow.Tree
