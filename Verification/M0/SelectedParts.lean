import M0.Certificates.Generation.SelectedParts
import Verification.M0.Mixed

/-! Use shorter reductions for selected ISA paths under a tight kernel
memory limit. The existing verifier still proves Selected.valid and
checks the same shared scans. The scope only changes the proposed cuts. -/
namespace M0.FileChecks.BoundedISA
open Lean Elab Command MachCSL M0.Runtime M0.Runtime.Reloc Family
open M0.Artifact (image)

/-- Maximum ordinary execution length per proof term in the bounded
dispatcher. This does not constrain the length of a complete path. -/
def cutLimit := 600

elab "partitioned_loop% " src:ident : term => do
  let tree ← embedded src
  let pool ← ScanCache.pool
  match (Feature.Mixed.Selected.propose image tree pool).bind
      (fun p => p.partition image tree cutLimit) with
  | .ok p => return toExpr p
  | .error msg => throwError "{msg}"

/-- Activate for one command with open scoped M0.FileChecks.BoundedISA.
Only the term that proposes the plan changes. ScanCache still verifies
the unchanged book, and every cut is rechecked by check_selected_loop. -/
scoped macro_rules
  | `(selected_loop% $src:ident) => `(partitioned_loop% $src)

end M0.FileChecks.BoundedISA
