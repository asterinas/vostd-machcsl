import M0.Runtime.Metadata.Borrow.Traversal.Slot
import M0.Runtime.Metadata.Borrow.Captured.Pointer
import M0.Runtime.Metadata.Borrow.Captured.Pages

/-! A sparse tree below root slot 448. Each present child describes
both a physical frame and its contents. The root frame itself stays in
the original DFS resource, outside the newly allocated subtree. -/
namespace M0.Runtime.Metadata.Borrow.Tree
open MachCSL M0.Early Allocation
open Rust.PostFdt (words)
open Iris Iris.BI

structure Table (α : Type) where
  page : PAddr
  get : Nat → α

abbrev Branch (α : Type) := Table (Option (Table α))
abbrev Leaf := Table PAddr
abbrev Middle := Branch PAddr
abbrev Top := Branch (Option Leaf)
abbrev Model := Option Top

variable {α : Type}

def Table.store (t : Table α) (i : Nat) (x : α) : Table α :=
  ⟨t.page,fun j => if j = i then x else t.get j⟩

@[simp] theorem Table.get_store (t : Table α) (i : Nat) (x : α) :
    (t.store i x).get i = x := ite_eq_left rfl

theorem Table.get_other (t : Table α) {i j : Nat} (x : α) (ne : j ≠ i) :
    (t.store i x).get j = t.get j := ite_eq_right ne

@[simp] theorem Table.same (t : Table α) (i : Nat) : t.store i (t.get i) = t := by
  have eq : (fun j => if j = i then t.get i else t.get j) = t.get := by
    funext j
    by_cases hit : j = i <;> simp [hit]
  rw [store,eq]

def empty (a : PAddr) : Branch α := ⟨a,fun _ => none⟩
def blank (a : PAddr) : Leaf := ⟨a,fun _ => 0⟩

def pointer : Option (Table α) → PAddr
  | some t => Encode.encoded t.page 0
  | none => 0

def entries (t : Branch α) (j : Nat) := pointer (t.get j)

def index3 (va : PAddr) := Captured.slotIndex va 27
def index2 (va : PAddr) := Captured.slotIndex va 18
def index1 (va : PAddr) := Captured.slotIndex va 9

def middle (m : Model) (va : PAddr) : Option Middle := m.bind fun t => t.get (index3 va)
def leaf (m : Model) (va : PAddr) : Option Leaf :=
  (middle m va).bind fun t => t.get (index2 va)

def lookup (m : Model) (va : PAddr) : PAddr :=
  ((leaf m va).map fun t => t.get (index1 va)).getD 0

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def child (describe : Table α → IProp GF) : Option (Table α) → IProp GF
  | some t => describe t
  | none => iprop(emp)

def upper (describe : Table α → IProp GF) (t : Branch α) : IProp GF := iprop%
  words t.page 512 (entries t) ∗ [∗list] j ∈ List.range 512, child describe (t.get j)

def leafPage (t : Leaf) : IProp GF := words t.page 512 t.get
def middlePage : Middle → IProp GF := upper leafPage
def topPage : Top → IProp GF := upper middlePage

def own (m : Model) : IProp GF := iprop%
  Traversal.marked 448 (pointer m) ∗ child topPage m

end M0.Runtime.Metadata.Borrow.Tree
