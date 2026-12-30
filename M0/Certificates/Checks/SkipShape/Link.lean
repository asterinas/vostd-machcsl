import M0.Certificates.Checks.SkipShape.Proof
import M0.Certificates.Family.Queries.Segments.Link

/-! Try repeated siblings only at the linked skip_node entry. Existing
canonical subtrees have priority. A cache miss permits ordinary steps. -/
namespace M0.Runtime.Reloc.Pattern.SkipShape
open MachCSL Family Family.Queries

variable [w : Stack.Window]

def find (dt : File) (h : Mask) (d : Data) (c : Cut) : List SkipShape → Option (Nat × Cut)
  | [] => none
  | x :: xs =>
    match x.applyAt dt h d c with
    | some t => some (x.blocks,t)
    | none => find dt h d c xs

def valid (xs : List SkipShape) : Bool := xs.all checked

theorem cons {x : SkipShape} {xs : List SkipShape} (code : x.checked = true)
    (rest : valid xs = true) : valid (x::xs) = true := by
  rw [valid,List.all_cons,code]
  exact rest

theorem find_ok {xs : List SkipShape} {dt : File} {h : Mask} {d : Data}
    {c t : Cut} {n : Nat} (fixed : Independent d) (good : valid xs = true)
    (hit : find dt h d c xs = some (n,t)) : Family.advance h d c n = some t := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [valid,List.all_cons] at good
    obtain ⟨code,rest⟩ := Bool.and_eq_true_iff.mp good
    rw [find] at hit
    split at hit
    · rename_i eq
      cases hit
      exact applyAt_ok code fixed eq
    exact ih rest hit

def rule {xs : List SkipShape} (good : valid xs = true) (dt : File) (h : Mask) (d : Data)
    (fixed : Independent d) (base : Segments.Rule h d) : Segments.Rule h d where
  apply pc s :=
    match base.apply pc s with
    | some q => some q
    | none => if pc == Sweep.startPC then find dt h d (Cut.freeze pc s) xs else none
  sound := by
    intro pc s n t hit
    split at hit
    · rename_i eq
      cases hit
      exact base.sound eq
    split at hit <;> try contradiction
    exact find_ok fixed good hit

end M0.Runtime.Reloc.Pattern.SkipShape

namespace M0.Runtime.Reloc.Family.Queries
open MachCSL

/-- The logger byte is the only additional source of literals during
extension discovery. All other descriptor reads are shared. -/
theorem feature_independent (img : Image) (dt : File) : Independent (Feature.data img dt) := by
  intro σ a op v h
  change Feature.featureExtra dt a op = some v at h
  have other := discover_independent img dt σ a op v
  cases op
  case lb =>
    simp only [Feature.featureExtra] at h
    split at h
    · cases h; rfl
    contradiction
  all_goals exact other h

end M0.Runtime.Reloc.Family.Queries
