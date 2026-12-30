import Verification.M0.Regression.ChildSource

/-! Insert two CPU records, relocate both tables and rename the peripheral
property and two siblings, including the last four unit-address bytes.
The target reuses the source's searches and sibling code. -/
namespace M0.IndependentTarget
open Lean MachCSL M0.Runtime M0.Runtime.Reloc Family M0.Regression M0.FileChecks
open M0.Artifact (image)

set_option maxRecDepth 65536
set_option maxHeartbeats 128000000

elab "short_target%" : term =>
  return fileExpr (MachCSL.Binary.File.pack (Independent.encode 1 true none [1,2] true 96
    ⟨"opaque","mux","thermal-control@9832"⟩))

def tree : File := short_target%

check_memory tree as count, memoryProof
check_route tree as route, enterProof, walkProof

example : metadata image tree route.children 3 = true := by kernel_rfl
example : Runtime.discover tree = some ⟨⟨0x80000000,0x08000000⟩,[1,2,0]⟩ := by kernel_rfl

run_cmd do
  let allowed ← Lean.collectAxioms ``Family.advance
  for name in [``Pattern.LookupShape.trace,``Pattern.ChildShape.instantiate,
               ``enterProof,``memoryProof,``walkProof] do
    let extra := (← Lean.collectAxioms name).filter fun n => n == ``sorryAx || !allowed.contains n
    unless extra.isEmpty do throwError "Additional axioms in {name}: {extra}"
  for (proofName,old) in [(``enterProof,``M0.IndependentSource.enterProofChecked),
                     (``memoryProof,``M0.IndependentSource.memoryProofChecked),
                     (``walkProofStep2,``M0.IndependentSource.walkProofStep0Checked),
                     (``walkProofStep3,``M0.IndependentSource.walkProofStep1Checked),
                     (``walkProofStep4,``M0.IndependentSource.walkProofStep2Checked),
                     (``walkProofStep1,``walkProofStep0Checked)] do
    let some body := (← getConstInfo proofName).value? (allowOpaque := true) | throwError "missing step"
    unless body.getUsedConstants.contains old do
      throwError "Expected {proofName} to use {old}"

/- Changing a name or an observed token must invalidate an entry.
Moving the cursor past a larger sibling need not invalidate the child. -/
run_cmd do
  let p := route.children.parent
  let pos := route.children.start
  let n := route.lookupBlocks
  let base := Fdt.word tree 8
  let some q := (← TraversalCache.lookups).find? (fun q => q.cpus image tree p pos n)
    | throwError "No checked root search"
  let changed := Edit.write tree (base+p-8) 1 0x78
  if q.cpus image changed p pos n || q.cpus image tree (p+4) pos n || q.cpus image tree p pos (n+1) then
    throwError "Modified CPU search must miss"
  let badKey := Edit.write tree (Fdt.word tree 12) 1 0
  if q.cpus image badKey p pos n then throwError "Truncated key must miss"
  let some item := route.children.items[3]? | throwError "Missing CPU"
  let s := item.step
  let f := Child.counting false
  let some x := (← TraversalCache.children).find? (fun x => x.fits image tree f s)
    | throwError "No checked child"
  let changed := Edit.write tree (base+s.pos) 4 4
  if x.fits image changed f s || x.fits image tree f {s with stop := s.stop+4} then
    throwError "Modified child must miss"
  let other := Binary.File.pack (Independent.encode 3 true none [1,2] true 96)
  let some moved := Child.Route.propose image other | throwError "No deeper route"
  let some item := moved.children.items[3]? | throwError "Missing relocated CPU"
  unless p != moved.children.parent && x.fits image other f item.step do
    throwError "Moving a subtree should retain its child proof"

end M0.IndependentTarget
