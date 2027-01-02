import Verification.M0.Regression.ISAString
import Verification.M0.Regression.Bytes

/-! Two 16-byte children test both sides of the aligned name lookup.
The first name has a three-byte stem and an early '@'. The next name
has no separator. It requires two word loads and a read-only ELF mask. -/
namespace M0.WideNames
open Lean Elab Command MachCSL M0.Runtime M0.Runtime.Reloc Family Family.Queries M0.FileChecks M0.ConfigChecks
open M0.Artifact (image)
open M0.Regression (rawBytes fileExpr word)
set_option maxRecDepth 65536
set_option maxHeartbeats 128000000

elab "long_names%" : term => do
  let raw := rawBytes dt1
  let data := MachCSL.Binary.File.pack (raw.extract 0 628 ++ "cpu@000000000000".toUTF8 ++
    word 0 ++ raw.extract 636 1028 ++ "cpu-topology-map".toUTF8 ++ word 0 ++ raw.extract 1036 raw.size)
  return fileExpr (Edit.write (Edit.write (Edit.write data 4 4 data.size)
    12 4 (Fdt.word dt1 12 + 24)) 36 4 (Fdt.word dt1 36 + 24))

def target : File := long_names%
example : Runtime.discover target = some ⟨⟨0x80000000,2^27⟩,[0]⟩ := by kernel_rfl
example : M0.VirtualQueries.iterators.accepts target = false := by kernel_rfl
run_cmd AdaptiveISA.prepareTraversal (mkIdent `target) (mkIdent `fresh)
example : freshIteratorSearch.accepts target = true := by kernel_rfl
-- Same width and alignment, different first word in the sibling's name.
example : freshIteratorSearch.accepts (Edit.put target 1040 122) = false := by kernel_rfl
check_route target as route, enterProof, walkProof

check_isa_properties target as plan, proof

private noncomputable def steps := plan.actions.flatMap fun
  | .batch phases => phases
  | _ => []

private noncomputable def wide := steps.filterMap fun
  | .wide b => some b
  | _ => none

example : wide =
    [{split:=true,compared:=true,cpu:=true},{split:=false,compared:=false,cpu:=false}] := by
  kernel_rfl

example : steps.countP (fun | .op (.blocks _) => true | _ => false) = 0 := by kernel_rfl

example : plan.masks = Feature.Masks.reference := by kernel_rfl

run_cmd do
  let some body := (← getConstInfo ``walkProof).value? (allowOpaque := true)
    | throwError "Missing iterator proof"
  unless body.getUsedConstants.contains ``Structural.Iterators.walk do
    throwError "Expected structural child calls for both names"
  M0.Regression.audit [``enterProof,``walkProof,``proof,``SkipFeature.Delimiter.Wide.classified]
end M0.WideNames
