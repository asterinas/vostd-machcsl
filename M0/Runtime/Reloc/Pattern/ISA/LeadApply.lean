import M0.Runtime.Reloc.Pattern.ISA.Apply
import M0.Runtime.Reloc.Pattern.ISA.Lead

/-! Check the unframed start separately from the per-CPU loop. -/
namespace M0.Runtime.Reloc.Pattern.ISA
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Rust.PostFdt

set_option maxHeartbeats 8000000
set_option maxRecDepth 65536

namespace Lead

def applyAt (img : Image) (dt : File) (h : Family.Mask) (c : Cut) : Option Cut := do
  let p ← parameters 0 (Fdt.word dt 12 - 1540) 0 0 0 0 0 0
  if same c (init.cut p) && Probe.accepts reads p h (Feature.data img dt) then
    some (target.cut p)
  else none

theorem applyAt_ok {img : Image} {dt : File} {h : Family.Mask} {c t : Cut}
    (hit : applyAt img dt h c = some t) :
    Family.advance h (Feature.data img dt) c count = some t := by
  obtain ⟨p,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  split at hit <;> try contradiction
  rename_i ok
  obtain ⟨eq,obs⟩ := Bool.and_eq_true_iff.mp ok
  cases hit
  rw [same_eq eq]
  exact correct obs

def advance (h : Family.Mask) (img : Image) (dt : File) (c : Cut) (n : Nat) :=
  if n = count then
    match applyAt img dt h c with
    | some t => some t
    | none => Family.advance h (Feature.data img dt) c n
  else Family.advance h (Feature.data img dt) c n

theorem advance_eq (h : Family.Mask) (img : Image) (dt : File) (c : Cut) (n : Nat) :
    advance h img dt c n = Family.advance h (Feature.data img dt) c n := by
  unfold advance
  split
  · subst n
    split
    · exact (applyAt_ok (by assumption)).symm
    rfl
  rfl

theorem push {h : Family.Mask} {img : Image} {dt : File} {post : Cut → Prop}
    {c q : Cut} {n : Nat} {xs : List (Nat × Cut)}
    (eq : advance h img dt c n = some q)
    (tail : Family.checked h (Feature.data img dt) post q xs) :
    Family.checked h (Feature.data img dt) post c ((n,q)::xs) := by
  rw [advance_eq] at eq
  exact Family.push eq tail

end Lead
end M0.Runtime.Reloc.Pattern.ISA
