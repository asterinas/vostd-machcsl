import Verification.M0.Regression.Audit
import Verification.M0.QueryReads
import Verification.M0.Regression.QuerySuffix

/-! An unchanged /chosen can be followed by padding or by entire new
nested devices. Infer which calls can share one trace from the file
itself, without naming the edited range in a certificate. -/
namespace M0.InferredSearch
open Lean MachCSL M0.Runtime M0.Runtime.Reloc Family M0.Regression M0.FileChecks
open private M0.QuerySuffix.edit from Verification.M0.Regression.QuerySuffix

set_option maxRecDepth 65536
set_option maxHeartbeats 128000000

private def nodes := nodeBytes "bus" (nodeBytes "irq" ByteArray.empty ++
  nodeBytes "spi" (nodeBytes "flash" ByteArray.empty)) ++ nodeBytes "rtc" ByteArray.empty

elab "inferred_tree% " k:num : term => do
  let pad := (List.range (nodes.size / 4)).foldl (fun xs _ => xs ++ word 4) ByteArray.empty
  return fileExpr (M0.QuerySuffix.edit (if k.getNat == 0 then pad else nodes)
    (if k.getNat == 2 then 24 else 8))

def source : File := inferred_tree% 0
def target : File := inferred_tree% 1
def earlier : File := inferred_tree% 2

-- Request the stronger unread-byte guards explicitly. An ordinary launch
-- can now derive the searches without producing any reusable read ranges.
section
open scoped M0.FileChecks.QueryReads
check_run source, arguments as indexedArguments
check_run source, reservations as indexedReservations
check_run source, initramfs as indexedInitrd
end

verify_input source as original

example : originalPlan.any (fun p => p.supervisor.isSome && p.reset.isSome) = true := by kernel_rfl

run_cmd do
  for (kind,prior) in [(``Queries.Search.arguments,``indexedArgumentsSaved),
      (``Queries.Search.initramfs,``indexedInitrdSaved)] do
    unless (← Archive.findQuery (mkCIdent ``target) kind) == some prior do
      throwError "Did not reuse the inferred source {prior}"
    if (← Archive.findQuery (mkCIdent ``earlier) kind).isSome then
      throwError "A change to a queried node must miss the cache"
  if (← Archive.findQuery (mkCIdent ``target) ``Queries.Search.reservations).isSome then
    throwError "The reservation search must visit the new subtree"
  M0.Regression.audit [``original,``indexedArgumentsSaved,``indexedInitrdSaved,``indexedReservationsSaved]

end M0.InferredSearch
