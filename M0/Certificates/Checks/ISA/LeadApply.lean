import M0.Certificates.Family.Queries.Segments.Link
import M0.Certificates.Checks.ISA.Apply
import M0.Certificates.Checks.ISA.Lead

/-! Check the unframed start separately from the per-CPU loop. -/
namespace M0.Runtime.Reloc.Pattern.ISA
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Rust.PostFdt
open Family.Queries

set_option maxHeartbeats 8000000
set_option maxRecDepth 65536

namespace Lead

def firstCPU (dt : File) :=
  536 + (rootCursors dt .platform).shift

def form (dt : File) := formAt dt (firstCPU dt)

def binding (dt : File) :=
  let base := firstCPU dt
  (parameters dt 0 (Fdt.word dt 12 - Pattern.namesBase) 0
    (dt.byte (base+8)-1) (dt.byte (base+9)-1) (dt.byte (base+10)-1) 0 0).map (·.cpu dt base)

def applyAt (img : Image) (dt : File) (h : Family.Mask) (c : Cut) : Option Cut := do
  let p ← binding dt
  if same c (init.cut p) &&
      (Probe.accepts (footprint (form dt)) p h (Feature.data img dt) && path.valid p h (Feature.data img dt)) then
    some ((target (form dt)).cut p)
  else none

theorem correct {f : Form} {img : Image} {dt : File} {p : Params} {h : Family.Mask}
    (obs : (Probe.accepts (footprint f) p h (Feature.data img dt) &&
      path.valid p h (Feature.data img dt)) = true) :
    Family.advance h (Feature.data img dt) (init.cut p) (count f) = some ((target f).cut p) := by
  have ok := code f
  unfold checked at ok
  split at ok
  · cases ok
  rename_i pf t k
  obtain ⟨pc,eq⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨obs,valid⟩ := Bool.and_eq_true_iff.mp obs
  have rr := Path.run_ok (u := room) rfl obs valid k
  rw [beq_iff_eq.mp pc,Same.eq (of_decide_eq_true eq)] at rr
  unfold Family.advance Snapshot.cut
  rw [Cut.thaw]
  change (Family.run h _ init.pc _ _).map _ = _
  rw [rr]
  rfl

theorem applyAt_ok {img : Image} {dt : File} {h : Family.Mask} {c t : Cut}
    (hit : applyAt img dt h c = some t) :
    Family.advance h (Feature.data img dt) c (count (form dt)) = some t := by
  obtain ⟨p,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  split at hit
  case isFalse => cases hit
  rename_i ok
  obtain ⟨eq,obs⟩ := Bool.and_eq_true_iff.mp ok
  cases hit
  rw [same_eq eq]
  exact correct obs

def advance (h : Family.Mask) (img : Image) (dt : File) (c : Cut) (n : Nat) :=
  let fallback := Segments.advance (Segments.names dt (Feature.data img dt) rfl rfl h) c
  if n = count (form dt) then
    match applyAt img dt h c with
    | some t => some t
    | none => fallback n
  else fallback n

theorem advance_eq (h : Family.Mask) (img : Image) (dt : File) (c : Cut) (n : Nat) :
    advance h img dt c n = Family.advance h (Feature.data img dt) c n := by
  dsimp only [advance]
  split
  · subst n
    split
    · exact (applyAt_ok (by assumption)).symm
    exact Segments.advance_eq _ _ _
  exact Segments.advance_eq _ _ _

theorem push {h : Family.Mask} {img : Image} {dt : File} {post : Cut → Prop}
    {c q : Cut} {n : Nat} {xs : List (Nat × Cut)}
    (eq : advance h img dt c n = some q)
    (tail : Family.checked h (Feature.data img dt) post q xs) :
    Family.checked h (Feature.data img dt) post c ((n,q)::xs) := by
  rw [advance_eq] at eq
  exact Family.push eq tail

end Lead
end M0.Runtime.Reloc.Pattern.ISA
