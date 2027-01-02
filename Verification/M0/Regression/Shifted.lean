import Verification.M0.Direct
import Verification.M0.Regression.Bytes

/-! A four-digit CPU unit address has a longer padded name. Moving
the strings block by four bytes also changes the UTF-8 paths before
the CPU node, including the memory lookup. -/
namespace M0.Shifted
open Lean MachCSL M0.Runtime M0.Runtime.Reloc Family M0.FileChecks M0.ConfigChecks
open M0.Artifact (image)

set_option maxRecDepth 65536
set_option maxHeartbeats 128000000

elab "four_digit_cpu%" : term => do
  let raw := M0.Regression.rawBytes dt1
  let data := MachCSL.Binary.File.pack (raw.extract 0 628 ++ "cpu@1000".toUTF8 ++
    ByteArray.mk #[0,0,0,0] ++ raw.extract 636 raw.size)
  let p := Edit.write (Edit.write (Edit.write (Edit.write data 4 4 data.size)
    12 4 (Fdt.word dt1 12 + 4)) 36 4 (Fdt.word dt1 36 + 4)) 684 4 0x1000
  return M0.Regression.fileExpr p

def target : File := four_digit_cpu%

example : Runtime.discover target = some ⟨⟨0x80000000,128 * 2^20⟩,[4096]⟩ := by kernel_rfl
example : (Queries.names target).isSome = false := by kernel_rfl
example : Pattern.Discovery.fits image target = false := by kernel_rfl

-- Keep the measured traversal for the three independent block-count checks.
check_traversal target as traversal
check_branches target as evidenceISA, evidenceISA_valid
run_cmd do
  certifyQueries (mkIdent `target) (mkIdent `evidence) (mkIdent `traversal)
    (mkIdent `evidence) (← `(Feature.Plan.evidence evidenceISA_valid (by kernel_rfl)))

example : evidence.memoryBlocks = 2504 := by kernel_rfl
example : evidence.route.lookupBlocks = 2523 := by kernel_rfl
example : evidence.route.children.items.map (fun x => x.step.blocks) = [1175,277] :=
  by kernel_rfl

end M0.Shifted
