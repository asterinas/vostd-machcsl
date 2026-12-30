import Verification.M0.Regression.RelocatedSuffix

/-! Use exactly the external target dispatcher. The strings table moved,
the root suffix grew, and one device is no longer counted as a CPU.
No source tree, cache or list of instruction bodies is passed here. -/
namespace M0.RelocatedLaunch
open Lean MachCSL M0.Runtime M0.Runtime.Reloc Family M0.FileChecks M0.Regression
open M0.RelocatedSuffix (long)

set_option maxRecDepth 65536
set_option maxHeartbeats 128000000

-- A NOP between root children hides the later /chosen node from
-- the linked reader. Move that same word after the last root child.
elab "trailing_root_nop%" : term => do
  let some tail := Traversal.Fields.afterBindings long | throwError "Missing structure suffix"
  let start := tail.start
  let last := start + tail.size - 8
  unless Fdt.word long start == 4 && Fdt.word long last == 2 &&
      Fdt.word long (last + 4) == 9 && start + 4 ≤ last do
    throwError "Expected the root NOP and the two final tokens"
  let bytes := rawBytes long
  return fileExpr (Binary.File.pack (bytes.extract 0 start ++ bytes.extract (start+4) last ++
    word 4 ++ bytes.extract last bytes.size))

def tree : File := trailing_root_nop%

verify_input tree as launch

example : launchPlan.map (·.resources) = some ⟨⟨0x80000000,0x08000000⟩,[3,0]⟩ :=
  by kernel_rfl
example : launchPlan.any (fun p => p.supervisor.isSome && p.reset.isSome) = true :=
  by kernel_rfl

run_cmd do
  let some body := (← getConstInfo ``launchTraversal).value? (allowOpaque := true)
    | throwError "Missing target traversal"
  unless body.getUsedConstants.contains ``Traversal.Library.derive do
    throwError "Expected automatic reuse of the imported instruction proofs"
  let allowed ← Lean.collectAxioms ``Runtime.fromCertifiedStub
  unless ← Archive.permitted allowed ``launch do throwError "Unexpected launch dependencies"

end M0.RelocatedLaunch
