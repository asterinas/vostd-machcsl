import M0.Certificates.Family.Traversal.Relocation
import Verification.M0.Regression.StructureSuffix

/-! Inserting four bytes after both resource nodes changes the alignment
of names and the actual linked search path. Learn this branch once.
The larger tree then inserts the nested devices without new code proofs. -/
namespace M0.RelocatedSuffix
open Lean MachCSL M0.Runtime M0.Runtime.Reloc Family M0.FileChecks M0.Regression
open M0.Artifact (image)

set_option maxRecDepth 65536
set_option maxHeartbeats 128000000

elab "suffix_nop% " src:ident : term => do
  let some dt := StructureSuffix.insert (← embedded src) (word 4)
    | throwError "No structure suffix"
  return fileExpr dt

def short : File := suffix_nop% M0.Reordered.tree
def long : File := suffix_nop% StructureSuffix.target

private def original : Traversal.Library := traversal_library%

example : (ISAFields.cache.derive image long (FromFile.harts long)).isSome = false := by kernel_rfl
example : (original.derive image StructureSuffix.target (FromFile.harts StructureSuffix.target)).isSome =
    true := by kernel_rfl
example : (original.derive image short (FromFile.harts short)).isSome = false := by kernel_rfl

check_traversal short as shifted

private def augmented : Traversal.Library := traversal_library%

def extended :=
  (augmented.relocate M0.Reordered.traversal long (FromFile.harts long)).get (by kernel_rfl)

theorem shortened : Traversal.Relocation extended.val M0.Reordered.traversal :=
  extended.property.symm

example : (long.size,Fdt.word long 12) =
    (M0.Reordered.tree.size + 180,Fdt.word M0.Reordered.tree 12 + 180) := by kernel_rfl
example : (M0.Reordered.traversal.route.lookupBlocks,shifted.route.lookupBlocks) =
    (1229,1263) := by kernel_rfl
example : extended.val.route.lookupBlocks = shifted.route.lookupBlocks := by kernel_rfl
example : Runtime.discover long = some ⟨⟨0x80000000,0x08000000⟩,[3,0]⟩ := by kernel_rfl

run_cmd do
  let allowed ← Lean.collectAxioms ``Runtime.fromCertifiedStub
  for name in [``shifted,``extended,``shortened,``Traversal.Library.relocate] do
    unless ← Archive.permitted allowed name do throwError "{name} added proof dependencies"

end M0.RelocatedSuffix
