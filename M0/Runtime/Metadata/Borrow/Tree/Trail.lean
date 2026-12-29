import M0.Runtime.Metadata.Borrow.Tree.Layer
import M0.Runtime.Metadata.Borrow.Tree.Index

/-! A traversal either reuses a present table or creates an empty one.
These alternatives are recorded separately for each level so that a
single update theorem can handle all possible allocation paths. -/
namespace M0.Runtime.Metadata.Borrow.Tree
open MachCSL

inductive Acquire {α : Type} (create : PAddr → Table α) : Option (Table α) → Table α → Prop
  | existing (t : Table α) : Acquire create (some t) t
  | fresh (a : PAddr) : Acquire create none (create a)

theorem Acquire.pick {α : Type} {old : Option (Branch α)} {t : Branch α}
    (h : Acquire empty old t) (j : Nat) :
    old.bind (fun q => q.get j) = t.get j := by
  cases h <;> rfl

theorem Acquire.read {old : Option Leaf} {f : Leaf} (h : Acquire blank old f) (j : Nat) :
    (old.map (fun q => q.get j)).getD 0 = f.get j := by
  cases h <;> rfl

structure Trail (m : Model) (va : PAddr) (t : Top) (u : Middle) (f : Leaf) : Prop where
  top : Acquire empty m t
  middle : Acquire empty (t.get (index3 va)) u
  leaf : Acquire blank (u.get (index2 va)) f

namespace Trail

theorem first (a b c va : PAddr) :
    Trail none va (empty a) (empty b) (blank c) :=
  ⟨.fresh a,.fresh b,.fresh c⟩

variable {m : Model} {va : PAddr} {t : Top} {u : Middle} {f : Leaf}

theorem oldMiddle (h : Trail m va t u f) (q : PAddr) :
    Tree.middle m q = t.get (index3 q) := h.top.pick _

theorem oldLeaf (h : Trail m va t u f) {q : PAddr} (same : index3 q = index3 va) :
    Tree.leaf m q = u.get (index2 q) := by
  rw [Tree.leaf,h.oldMiddle,same,h.middle.pick]

theorem oldEntry (h : Trail m va t u f) {q : PAddr} (same : parent q = parent va) :
    lookup m q = f.get (index1 q) := by
  obtain ⟨same3,same2⟩ := (parent_eq ..).mp same
  rw [lookup,h.oldLeaf same3,same2,h.leaf.read]

theorem middlePage (h : Trail m va t u f) (x q : PAddr) :
    (Tree.middle (putValue t u f va x) q).map Table.page =
      if index3 q = index3 va then some u.page else (Tree.middle m q).map Table.page := by
  rw [h.oldMiddle]
  by_cases same : index3 q = index3 va
  · rw [ite_eq_left same]
    simp [putValue,putLeaf,putMiddle,Tree.middle,same,Table.store]
  rw [ite_eq_right same]
  simp [putValue,putLeaf,putMiddle,Tree.middle,Table.get_other _ _ same]

theorem leafPage (h : Trail m va t u f) (x q : PAddr) :
    (Tree.leaf (putValue t u f va x) q).map Table.page =
      if parent q = parent va then some f.page else (Tree.leaf m q).map Table.page := by
  simp only [parent_eq]
  by_cases same3 : index3 q = index3 va
  · rw [h.oldLeaf same3]
    by_cases same2 : index2 q = index2 va <;>
      simp [putValue,putLeaf,putMiddle,Tree.leaf,Tree.middle,same3,same2,Table.store]
  rw [Tree.leaf,Tree.leaf,h.oldMiddle]
  simp [putValue,putLeaf,putMiddle,Tree.middle,same3,Table.get_other _ _ same3]

theorem query (h : Trail m va t u f) (x q : PAddr) :
    lookup (putValue t u f va x) q =
      if position q = position va then x else lookup m q := by
  simp only [position_eq]
  by_cases same : parent q = parent va
  · rw [h.oldEntry same]
    obtain ⟨same3,same2⟩ := (parent_eq ..).mp same
    simp [putValue,putLeaf,putMiddle,lookup,Tree.leaf,Tree.middle,same,same3,same2,Table.store]
  rw [ite_eq_right (fun hit => same hit.1),lookup,lookup]
  by_cases same3 : index3 q = index3 va
  · have same2 : index2 q ≠ index2 va := fun eq => same ((parent_eq ..).mpr ⟨same3,eq⟩)
    rw [h.oldLeaf same3]
    simp [putValue,putLeaf,putMiddle,Tree.leaf,Tree.middle,same3,Table.get_other _ _ same2]
  rw [Tree.leaf,Tree.leaf,h.oldMiddle]
  simp [putValue,putLeaf,putMiddle,Tree.middle,Table.get_other _ _ same3]

end Trail
end M0.Runtime.Metadata.Borrow.Tree
