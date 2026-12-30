import M0.Certificates.Family.Observed
import Verification.M0.External

/-! Use the source certificate to prove a whole family of files at once.
Changing the launch request or selecting another compatible target does
not require checking the symbolic interpreter again. -/
namespace M0.FileChecks
open Lean Elab Command MachCSL M0.Runtime M0.Runtime.Reloc Family
open M0.Artifact (image)

set_option maxRecDepth 65536
set_option maxHeartbeats 128000000

/-- Export an existing selected or traced certificate without running the
interpreter again. A checked traversal with both ISA branches works too. -/
macro "verify_observed_source " src:ident " using " cert:term " as " profile:ident : command =>
  `(def $profile : Observed.Profile image $src :=
    Observed.Profile.of_certificate (c := $cert)
      ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl,by decide +kernel,by kernel_rfl⟩)

/-- Check a fresh source through the ordinary dispatcher. The shared pattern
produces a Ready proof. The other paths export a Certificate directly. -/
elab "verify_observed_source " src:ident " as " file:ident ", " profile:ident : command => do
  deriveFile src file
  let ready := mkIdent (file.getId.appendAfter "Ready")
  let cert := mkIdent (file.getId.appendAfter "Certificate")
  if (← getEnv).contains ((← getCurrNamespace) ++ ready.getId) then
    elabCommand (← `(verify_observed_source $src using FromFile.Ready.certificate $ready as $profile))
  else
    unless (← getEnv).contains ((← getCurrNamespace) ++ cert.getId) do
      throwError "An observed source needs a nonempty CPU selection"
    elabCommand (← `(verify_observed_source $src using $cert as $profile))

private theorem noLayouts : VerifiedLayouts image [] := by simp [VerifiedLayouts]

/-- Reuse the search and CPU iterator under the broader scan mask. Only
the ISA path is checked again. Keep the ordinary representative and
rejection rules for a target without any active CPUs. -/
private def reprobe (target base : Ident) (profile : Term) (file : Ident) (tree : File) :
    CommandElabM Unit := do
  if FromFile.harts tree == 0 then
    return ← freshInput target file
  logInfo m!"{target.getId.eraseMacroScopes} reuses the traversal of {base.getId.eraseMacroScopes} and checks the selected ISA path"
  let plan := mkIdent (file.getId.appendAfter "ISA")
  let valid := mkIdent (file.getId.appendAfter "Valid")
  elabCommand (← `(check_selected_loop $target as $plan, $valid))
  elabCommand (← `(theorem $file : BootFile $target :=
    Observed.Profile.reprobe (src := $base) (dt := $target) $profile
      (by as_aux_lemma => kernel_rfl) (by as_aux_lemma => kernel_rfl)
      (Feature.Mixed.Selected.evidence $valid (Agreement.refl _ _))))

/-- Prefer a complete observed hit or an all-selections profile. A change
to CPU status can reuse the traversal even when neither profile covers
the target ISA path. A structural change uses the ordinary dispatcher. -/
syntax "verify_input " ident " using_observed " "[" (ident " => " ident),* "]"
    (" otherwise " "[" ident,* "]" ident)? " as " ident : command

elab_rules : command
  | `(verify_input $target:ident using_observed [$[$sources:ident => $profiles:ident],*]
      $[otherwise [$refs:ident,*] $layouts:ident]? as $name:ident) => do
    let tree ← liftTermElabM (embedded target)
    let mut partialHit : Option (Ident × Term) := none
    for src in sources, proof in profiles do
      let src : Ident := src
      let base ← liftTermElabM (embedded src)
      if Observed.accepts base tree then
        logInfo m!"{target.getId.eraseMacroScopes} reuses the observed CPU path of {src.getId.eraseMacroScopes}"
        emitCachedInput target name (← `(Observed.Profile.certifies (src := $src) $proof (by kernel_rfl)))
        return
      if partialHit.isNone && Observed.sameLayout base tree then
        partialHit := some (src,proof)
    let fallback := match partialHit with
      | some (src,proof) => fun file => reprobe target src proof file tree
      | none => freshInput target
    match refs, layouts with
    | some inputs, some verified =>
      verifyInput target inputs.getElems verified name fallback
    | _, _ =>
      verifyInput target #[] (mkCIdent ``noLayouts) name fallback

end M0.FileChecks
