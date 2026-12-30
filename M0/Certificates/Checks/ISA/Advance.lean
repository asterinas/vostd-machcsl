import M0.Certificates.Family.Queries.Segments.Link
import M0.Certificates.Checks.ISA.Tail

/-! Select a regular loop arm or the final traversal. Even the
instruction count supplied by the search is checked. -/
namespace M0.Runtime.Reloc.Pattern.ISA
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Rust.PostFdt
open Family.Queries

set_option maxHeartbeats 8000000
set_option maxRecDepth 65536

def tryArm (a : Arm) (img : Image) (dt : File) (h : Family.Mask) (c : Cut) :
    Option (Nat × Cut) :=
  match applyAt a img dt h c with
  | some t => some t
  | none => if a == .inspect then none else Tail.check img dt h (a == .disabled) c

theorem tryArm_ok {img : Image} {dt : File} {h : Family.Mask} {c t : Cut} {n : Nat} {a : Arm}
    (ok : tryArm a img dt h c = some (n,t)) :
    Family.advance h (Feature.framed img dt) c n = some t := by
  unfold tryArm at ok
  split at ok
  · rename_i r hit
    cases ok
    exact applyAt_ok hit
  split at ok <;> try contradiction
  exact Tail.check_ok ok

def armFor (c : Cut) (n : Nat) : Option Arm :=
  if c.pc == entry.pc then some (if n == probe.count then .inspect else .disabled)
  else if c.pc == resume.pc then some .resume
  else none

def advance (h : Family.Mask) (img : Image) (dt : File) (c : Cut) (n : Nat) : Option Cut :=
  let fallback := Segments.advance (Segments.names dt (Feature.framed img dt) rfl rfl h) c
  match (armFor c n).bind (fun a => tryArm a img dt h c) with
  | some (m,t) => if n = m then some t else fallback n
  | none => fallback n

theorem advance_eq (h : Family.Mask) (img : Image) (dt : File) (c : Cut) (n : Nat) :
    advance h img dt c n = Family.advance h (Feature.framed img dt) c n := by
  dsimp only [advance]
  split
  · rename_i m t hit
    obtain ⟨a,_,ok⟩ := Option.bind_eq_some_iff.mp hit
    split
    · subst n; exact (tryArm_ok ok).symm
    exact Segments.advance_eq _ _ _
  exact Segments.advance_eq _ _ _

theorem push {h : Family.Mask} {img : Image} {dt : File} {post : Cut → Prop}
    {c q : Cut} {n : Nat} {xs : List (Nat × Cut)}
    (eq : advance h img dt c n = some q)
    (tail : Family.checked h (Feature.framed img dt) post q xs) :
    Family.checked h (Feature.framed img dt) post c ((n,q)::xs) := by
  rw [advance_eq] at eq
  exact Family.push eq tail

end M0.Runtime.Reloc.Pattern.ISA
