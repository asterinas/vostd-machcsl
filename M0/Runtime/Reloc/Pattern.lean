import M0.Runtime.Reloc.Pattern.Topology
import M0.Runtime.Reloc.Family.Transfer

/-! Reuse the verified CPU iterator whenever the request matches its
observations or the topology loop. Children of other shapes retain the
original per-child checking procedure. -/
namespace M0.Runtime.Reloc.Pattern
open MachCSL Child

/-- Check a child using only the reusable instruction proofs. -/
def shared (img : Image) (dt : File) (first : Bool) (s : Step) :=
  fits img dt first s || Topology.fits img dt first s

theorem shared_ok {img : Image} {dt : File} {first : Bool} {s : Step}
    (ok : shared img dt first s = true) :
    Family.child img dt (counting first) s = true := by
  rcases Bool.or_eq_true_iff.mp ok with h|h
  · exact child_ok h
  · exact Topology.child_ok h

/-- Record separately when an entire list can use the verified cases.
There is no count, ordering, or status restriction in this lemma. The
caller's metadata check still validates the cursor chain and file. -/
def covered (img : Image) (dt : File) : List Item → Bool → Bool
  | [], _ => true
  | x :: xs, first => shared img dt first x.step && covered img dt xs false

theorem covered_ok {img : Image} {dt : File} {xs : List Item} {first : Bool}
    (ok : covered img dt xs first = true) : Family.walk img dt xs first = true := by
  induction xs generalizing first with
  | nil => rfl
  | cons x xs ih =>
    rw [covered,Bool.and_eq_true] at ok
    exact Bool.and_eq_true_iff.mpr ⟨shared_ok ok.1,ih ok.2⟩

def guarded (img : Image) (dt : File) (first : Bool) (s : Step) : Bool :=
  shared img dt first s || Family.child img dt (counting first) s

theorem guarded_eq (img : Image) (dt : File) (first : Bool) (s : Step) :
    guarded img dt first s = Family.child img dt (counting first) s := by
  unfold guarded
  cases h : shared img dt first s with
  | false => rfl
  | true => rw [shared_ok h]

/-- The non-family checker need not reject an unmatched child that reads
one of the masked fields. Keep its original fallback and postcondition. -/
def valid (img : Image) (dt : File) (first : Bool) (parent pos : Nat) (x : Item) :=
  x.step.parent == parent && x.step.pos == pos &&
    (shared img dt first x.step || Child.check img dt (counting first) x.step) &&
    x.kind.matchesFile img dt first x.step

theorem valid_eq (img : Image) (dt : File) (first : Bool) (parent pos : Nat) (x : Item) :
    valid img dt first parent pos x = x.valid img dt first parent pos := by
  unfold valid Item.valid
  cases h : shared img dt first x.step with
  | false => rfl
  | true =>
    have k := (Family.Agreement.refl _ dt).child_ok (shared_ok h)
    rw [k]

end M0.Runtime.Reloc.Pattern
