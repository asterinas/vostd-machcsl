import Verification.M0.Search.Structural
import Verification.M0.Search.Split
import M0.Certificates.Generation.ISA

/-! Check both ISA branches at every CPU slot without requiring the
shared search lengths. The traversal, the three queries and the ISA
loop supply independent evidence to the ordinary family certificate. -/
namespace M0.FileChecks
open Lean Elab Command MachCSL M0.Runtime M0.Runtime.Reloc Family Family.FromFile
open M0.Artifact (image)

set_option maxRecDepth 65536
set_option maxHeartbeats 128000000

elab "extension_plan% " src:ident : term => do
  Feature.proposeLoop image (← embedded src)

elab "check_branches " src:ident " as " p:ident ", " h:ident : command => do
  elabCommand (← `(def $p : Feature.Plan := extension_plan% $src))
  elabCommand (← `(theorem $h : Feature.Plan.valid image $src $p := by check_isa_plan))

/-- A new child shape can invalidate just one search. Keep every matching
query proof, constructing dynamic cuts only for the searches that miss. -/
def checkSearches (src args reserve initrd : Ident) :
    CommandElabM Bool := do
  let tree ← liftTermElabM (embedded src)
  let shared := argsFit tree
  let symbolic ← if shared then pure false else Structural.check src args
  if shared then
    elabCommand (← `(theorem $args : argumentRun $src (Queries.schedule $src .arguments).sum :=
      Queries.args_ok (arguments_ok (by check_arguments $src))))
  else unless symbolic do
    elabCommand (← `(check_run $src, arguments as $args))
  let aligned := reserveFit tree
  let tables ← if aligned then pure false else Structural.checkTables src reserve
  if aligned then
    elabCommand (← `(theorem $reserve : reserveRun $src (Queries.schedule $src .reservations).sum :=
      Queries.trace (w := Stack.Window.deep) (reservations_ok (by check_reservations $src))))
  else unless tables do
    elabCommand (← `(check_run $src, reservations as $reserve))
  let later := initrdFit tree
  let structural ← if later then pure false else Structural.checkCollection src initrd
  if later then
    elabCommand (← `(theorem $initrd : initrdRun $src (Queries.schedule $src .initramfs).sum :=
      Queries.trace (w := Stack.Window.deep) (initramfs_ok (by check_initrd $src))))
  else unless structural do
    elabCommand (← `(check_run $src, initramfs as $initrd))
  return symbolic || tables || structural

end M0.FileChecks
