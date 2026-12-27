import M0.Runtime.Reloc.Pattern.Instance
import M0.Runtime.Reloc.Family.Transfer

/-! Reuse the verified CPU iterator whenever the request matches its
observations. Children of other shapes, including cpu-map, retain the
original per-child checking procedure. -/
namespace M0.Runtime.Reloc.Pattern
open MachCSL Child

/-- Record separately when an entire list can use the verified cases.
There is no count, ordering, or status restriction in this lemma. The
caller's metadata check still validates the cursor chain and file. -/
def covered (img : Image) (dt : File) : List Item → Bool → Bool
  | [], _ => true
  | x :: xs, first => fits img dt first x.step && covered img dt xs false

theorem covered_ok {img : Image} {dt : File} {xs : List Item} {first : Bool}
    (ok : covered img dt xs first = true) : Family.walk img dt xs first = true := by
  induction xs generalizing first with
  | nil => rfl
  | cons x xs ih =>
    rw [covered,Bool.and_eq_true] at ok
    exact Bool.and_eq_true_iff.mpr ⟨child_ok ok.1,ih ok.2⟩

def guarded (img : Image) (dt : File) (first : Bool) (s : Step) : Bool :=
  fits img dt first s || Family.child img dt (counting first) s

theorem guarded_eq (img : Image) (dt : File) (first : Bool) (s : Step) :
    guarded img dt first s = Family.child img dt (counting first) s := by
  unfold guarded
  cases h : fits img dt first s with
  | false => rfl
  | true => rw [child_ok h]

/-- The non-family checker need not reject an unmatched child that reads
one of the masked fields. Keep its original fallback and postcondition. -/
def valid (img : Image) (dt : File) (first : Bool) (parent pos : Nat) (x : Item) :=
  x.step.parent == parent && x.step.pos == pos &&
    (fits img dt first x.step || Child.check img dt (counting first) x.step) &&
    x.kind.matchesFile img dt first x.step

theorem valid_eq (img : Image) (dt : File) (first : Bool) (parent pos : Nat) (x : Item) :
    valid img dt first parent pos x = x.valid img dt first parent pos := by
  unfold valid Item.valid
  cases h : fits img dt first x.step with
  | false => rfl
  | true =>
    have k := (Family.Agreement.refl _ dt).child_ok (child_ok h)
    rw [k]

end M0.Runtime.Reloc.Pattern
