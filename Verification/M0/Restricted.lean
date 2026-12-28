import M0.Certificates.Family.Restricted.Link
import Verification.M0.Traverse

/-! A reusable source profile for heterogeneous CPUs. Check the enabled
and disabled arms of each available slot, and the actual disabled branch
of every slot that must remain off. Ordinary Uniform sources continue
to require both outcomes for every slot. -/

namespace M0.FileChecks
open Lean Elab Command MachCSL M0.Runtime M0.Runtime.Reloc Family Family.FromFile
open M0.Artifact (image)

set_option maxRecDepth 65536
set_option maxHeartbeats 128000000

private def checkPrefix (p : Feature.Plan) : CommandElabM Term := do
  let mut proof ← `(Restricted.Prefix.suffix (Feature.Loop.done (by decide +kernel)))
  let mut last := true
  for r in p.rounds.reverse do
    let tail := proof
    if r.probe.isEmpty then
      proof ← `(Restricted.Prefix.skip (by kernel_rfl) (by decide +kernel)
        (by check_isa_parts) $tail)
    else if last then
      proof ← `(Restricted.Prefix.suffix (Feature.Loop.last (by check_isa_round)))
    else
      proof ← `(Restricted.Prefix.step (by check_isa_round) $tail)
    last := false
  return proof

elab "restricted_loop% " src:ident : term => do
  match Feature.proposeRestricted image (← embedded src) with
  | .error msg => throwError "{msg}"
  | .ok p => return toExpr p

elab "check_restricted_loop " src:ident " as " p:ident ", " h:ident : command => do
  let tree ← liftTermElabM (embedded src)
  let proof ← match Feature.proposeRestricted image tree with
    | .error msg => throwError "{msg}"
    | .ok plan => checkPrefix plan
  elabCommand (← `(def $p : Feature.Plan := restricted_loop% $src))
  elabCommand (← `(theorem $h : Restricted.Valid image $src $p :=
    ⟨by check_isa_parts,$proof⟩))

elab "verify_restricted_source " src:ident " as " file:ident ", " profile:ident : command => do
  let decl := fun (suffix : String) => mkIdent (profile.getId.appendAfter suffix)
  let p := decl "ISA"
  let h := decl "Valid"
  let t := decl "Traversal"
  let a := decl "Arguments"
  let b := decl "Reservations"
  let d := decl "Initrd"
  let c := decl "Certificate"
  let tree ← liftTermElabM (embedded src)
  elabCommand (← `(check_restricted_loop $src as $p, $h))
  elabCommand (← `(check_traversal $src as $t))
  if argsFit tree && reserveFit tree && initrdFit tree then
    elabCommand (← `(theorem $a : argsFit $src = true := by check_arguments $src))
    elabCommand (← `(theorem $b : reserveFit $src = true := by check_reservations $src))
    elabCommand (← `(theorem $d : initrdFit $src = true := by check_initrd $src))
    elabCommand (← `(def $c := Traversal.certificate $t (Queries.args_ok (arguments_ok $a))
      (Queries.tables_ok (by decide +kernel) (reservations_ok $b) (initramfs_ok $d))
      (by kernel_rfl) (Restricted.Valid.evidence $h (by kernel_rfl))))
  else
    elabCommand (← `(check_run $src, arguments as $a))
    elabCommand (← `(check_run $src, reservations as $b))
    elabCommand (← `(check_run $src, initramfs as $d))
    elabCommand (← `(def $c := Traversal.certificate $t $a ⟨by decide +kernel,$b,$d⟩
      (by kernel_rfl) (Restricted.Valid.evidence $h (by kernel_rfl))))
  elabCommand (← `(theorem $file : BootFile $src := BootFile.of_searches $c))
  elabCommand (← `(theorem $profile : Restricted.Profile image $src :=
    Restricted.profile (c := $c)
      ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl,by kernel_rfl,by decide +kernel⟩ $h))

theorem BootFile.of_restricted {src dt : File} (proof : Restricted.Profile image src)
    (ok : Restricted.accepts src dt = true) : BootFile dt :=
  proof ok

end M0.FileChecks
