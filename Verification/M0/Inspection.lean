import Verification.M0.Branches
import Verification.M0.BootProof
import Verification.M0.Launch

/-! A layout can miss the fast ISA checks even if the program observes
the same two masks. Propose branch boundaries for that file and prove
their executions before combining them with the other parser checks. -/
namespace M0.FileChecks
open Lean Elab Command MachCSL M0.Runtime M0.Runtime.Reloc
open M0.Artifact (image)

set_option maxHeartbeats 64000000
set_option maxRecDepth 65536

/-- The checked plan covers both choices of status at every CPU slot.
It can also be used as the basis of a new Uniform proof. -/
elab "inspect_boot " src:ident " as " result:ident : command => do
  let decl := fun (suffix : String) => mkIdent (result.getId.appendAfter suffix)
  let p := decl "ISA"
  let h := decl "ISA_valid"
  let ch := decl "Chosen"
  let tab := decl "Tables"
  let rd := decl "Initrd"
  let tree ← liftTermElabM (embedded src)
  if Feature.Canonical.accepts image tree (Feature.Canonical.offsets tree) then
    elabCommand (← `(abbrev $p : Feature.Plan := Feature.Canonical.layout $src))
    elabCommand (← `(derive_boot $src as $ch, $tab, $rd, $result))
  else
    logInfo m!"Checking individual ISA branches for {src.getId}"
    elabCommand (← `(def $p : Feature.Plan := extension_plan% $src))
    elabCommand (← `(theorem $h : Feature.Plan.valid image $src $p := by check_isa_plan))
    elabCommand (← `(derive_boot_with $src using $p, $h as $ch, $tab, $rd, $result))

end M0.FileChecks
