import M0.Certificates.Family.Mixed.Rebase
import Verification.M0.Derive

/-! A reusable source profile for heterogeneous CPUs. Check the enabled
and disabled arms of each available slot, including compatible CPUs
that were initially disabled. Check the actual disabled branch of
every slot that must remain off. Ordinary Uniform sources continue
to require both outcomes for every slot. -/

namespace M0.FileChecks
open Lean Elab Command MachCSL M0.Runtime M0.Runtime.Reloc Family Family.FromFile
open M0.Artifact (image)

set_option maxRecDepth 65536
set_option maxHeartbeats 128000000

/-- A reusable parser template may have no active CPU. Neither mode
can actually launch that file, even if a representative can boot. -/
theorem noLaunch_of_empty {dt : File} {r : Resources}
    (read : Runtime.discover dt = some r) (off : r.ids = [])
    (m : MachineConfig) (img : Image) (fw : Nat) :
    (∀ pa hid, ¬ LaunchConditions m img dt pa fw hid) ∧
    (∀ a, ¬ ResetConditions m img dt fw a) := by
  have impossible {pa hid} (s : Runtime.Selection m dt pa fw hid) : False := by
    have eq := Option.some.inj (s.input.decoded.symm.trans read)
    have active : 0 < s.input.resources.ids.length := Nat.zero_lt_of_lt s.index.isLt
    rw [eq,off] at active
    exact Nat.not_lt_zero _ active
  exact ⟨fun _ _ ⟨s,_⟩ => impossible s,fun _ ⟨s,_⟩ => impossible s⟩

theorem BootFile.of_no_harts {dt : File} (off : FromFile.harts dt = 0) : BootFile dt := by
  intro r read active
  rw [← FromFile.harts_eq read,off] at active
  exact False.elim (Nat.not_lt_zero _ active)

/-- For mixed encodings, try only actual editable slots.
The representative must supply both the enabled path and the join
back from the disabled path at the selected index. -/
private def mixedRepresentative (tree : File) (nodes : List Fdt.Node)
    (pool : Array Feature.Mixed.Scan) : Option (Nat × Nat) := do
  for node in nodes do
    if !node.named "cpu" then continue
    let some prop := node.get "status" | continue
    let pos := prop.off
    let some width := Feature.Mixed.editableWidth tree prop | continue
    let base := Feature.paint tree pos true width
    if let .ok p := Feature.Mixed.propose image base pool then
      if p.steps.any (fun | .choice r => r.pos == pos | _ => false) then
        return (pos,prop.len)
  none

/-- An empty template supplies no ISA execution. Check an enabled
representative, then transfer its permissions back to the template.
A boot still requires a nonempty count decoded from the target. -/
elab "verify_restricted_source " src:ident " as " file:ident ", " profile:ident : command => do
  let dt ← liftTermElabM (embedded src)
  let some tree := Fdt.parse dt | throwError "Invalid DTB"
  if tree.children.any (fun n => (Fdt.hartId dt n).isSome) then
    mixedBoot src file (some profile)
    return
  let some (pos,size) := mixedRepresentative dt tree.children (← ScanCache.pool)
    | throwError "No editable CPU slot supplied a usable ISA representative"
  let decl := fun (suffix : String) => mkIdent (profile.getId.appendAfter suffix)
  let base := decl "Representative"
  let proof := decl "Active"
  let c := decl "ActiveCertificate"
  let p := decl "ActiveISA"
  let index := Syntax.mkNumLit (toString pos)
  let width := Syntax.mkNumLit (toString size)
  elabCommand (← `(def $base : File := sample_active% $src, $index, $width))
  mixedBoot base (decl "ActiveFile") (some proof)
  elabCommand (← `(theorem $profile : Family.Mixed.Profile image $src
      (Family.Certificate.route $c).children $p :=
    Family.Mixed.Profile.rebase $proof
      (by as_aux_lemma => kernel_rfl) (by as_aux_lemma => kernel_rfl)
      (by as_aux_lemma => kernel_rfl)
      (masks_eq (by as_aux_lemma => kernel_rfl)) (masks_eq (by as_aux_lemma => kernel_rfl))
      (beq_iff_eq.mp (by as_aux_lemma => kernel_rfl))
      (by unfold Edit.packed; decide +kernel) (by unfold Edit.packed; decide +kernel)))
  elabCommand (← `(theorem $file : BootFile $src := BootFile.of_no_harts (by kernel_rfl)))

end M0.FileChecks
