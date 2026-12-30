import M0.Certificates.Family.Traversal.Derive
import M0.Certificates.Family.Traversal.Reuse
import Verification.M0.External

/-! Supply a traversal profile instead of an example tree. The source
and its saved cursor offsets are no longer needed. Recheck the other
queries and the selected extension loop on the requested file. -/
namespace M0.FileChecks
open Lean Elab Command MachCSL M0.Runtime M0.Runtime.Reloc Family
open M0.Artifact (image)

/-- A completed traversal or a library of checked instruction bodies can
discharge the same obligation. Neither supplies the ISA or query proofs. -/
elab "verify_input " src:ident " using_traversal " profile:ident " as " name:ident :
    command => do
  let decl := fun (suffix : String) => mkIdent (name.getId.appendAfter suffix)
  let t := decl "Traversal"
  let a := decl "Arguments"
  let b := decl "Reservations"
  let c := decl "Initrd"
  let p := decl "ISA"
  let h := decl "Valid"
  let cert := decl "Certificate"
  let info ← getConstInfo (← resolveGlobalConstNoOverload profile)
  if info.type.isAppOf ``Traversal then
    elabCommand (← `(def $t : Traversal image $src (FromFile.harts $src) :=
      Traversal.retarget $profile
        (Agreement.check (by as_aux_lemma => kernel_rfl))
        (masks_eq (by as_aux_lemma => kernel_rfl))
        (by as_aux_lemma => decide +kernel) (by as_aux_lemma => kernel_rfl)))
  else
    elabCommand (← `(def $t := (($profile).derive image $src
      (FromFile.harts $src)).get (by kernel_rfl)))
  elabCommand (← `(check_selected_loop $src as $p, $h))
  checkSearches src a b c
  elabCommand (← `(def $cert := Traversal.certificate $t $a ⟨by decide +kernel,$b,$c⟩
    (by kernel_rfl) (Feature.Mixed.Selected.evidence $h)))
  emitCachedInput src name (← `(BootFile.of_searches $cert))

end M0.FileChecks
