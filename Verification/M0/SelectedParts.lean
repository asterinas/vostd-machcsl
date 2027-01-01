import M0.Certificates.Generation.SelectedParts
import Verification.M0.Mixed

/-! Use shorter reductions for selected ISA paths under a tight kernel
memory limit. The structural route already partitions its own mixed operations.
The scope below only changes proposals on the ordinary route. -/
namespace M0.FileChecks.BoundedISA
open Lean Elab Command MachCSL M0.Runtime M0.Runtime.Reloc Family
open M0.Artifact (image)

/-- Maximum ordinary execution length per proof term in the bounded
dispatcher. This does not constrain the length of a complete path. -/
def cutLimit := 600

elab "partitioned_loop% " src:ident : term =>
  return toExpr (← proposeSelected src (some cutLimit))

/-- Activate for one command with open scoped M0.FileChecks.BoundedISA.
Only the term that proposes the plan changes. ScanCache still verifies
the unchanged book, and every transition is checked by the same proof. -/
scoped macro_rules
  | `(selected_loop% $src:ident) => `(partitioned_loop% $src)

end M0.FileChecks.BoundedISA
