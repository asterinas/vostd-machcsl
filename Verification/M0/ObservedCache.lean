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
  `(theorem $profile : Observed.Profile image $src :=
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

/-- Try several observed sources in order. A miss falls through to the
ordinary layout cache and then to verification of the new file. Both the
winning byte comparison and the launch proposal are checked by the kernel. -/
syntax "verify_input " ident " using_observed " "[" (ident " => " ident),* "]"
    (" otherwise " "[" ident,* "]" ident)? " as " ident : command

elab_rules : command
  | `(verify_input $target:ident using_observed [$[$sources:ident => $profiles:ident],*]
      $[otherwise [$refs:ident,*] $layouts:ident]? as $name:ident) => do
    let tree ← liftTermElabM (embedded target)
    for src in sources, proof in profiles do
      let src : Ident := src
      let base ← liftTermElabM (embedded src)
      if Observed.accepts base tree then
        logInfo m!"{target.getId.eraseMacroScopes} reuses the observed CPU path of {src.getId.eraseMacroScopes}"
        emitCachedInput target name (← `(Observed.Profile.certifies (src := $src) $proof (by kernel_rfl)))
        return
    match refs, layouts with
    | some inputs, some verified =>
      elabCommand (← `(verify_input $target using [$inputs,*] $verified as $name))
    | _, _ =>
      elabCommand (← `(verify_input $target using [] noLayouts as $name))

end M0.FileChecks
