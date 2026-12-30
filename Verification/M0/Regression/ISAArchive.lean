import Verification.M0.Automatic
import Verification.M0.Regression.ISAFields

/-! The original tree has a plain traversal. A mixture of the two sets
of ISA strings needs the guarded traversal. A further edit outside the
guard falls back to the imported instruction bodies. -/
namespace M0.ISAFields
open Lean MachCSL M0.Runtime M0.Runtime.Reloc Family M0.FileChecks M0.Regression
open M0.Artifact (image)
open M0.Reordered (tree)

set_option maxRecDepth 65536
set_option maxHeartbeats 128000000

elab "mixed_isa_tree%" : term => do
  let some h := slots.head? | throwError "Missing ISA payload"
  return fileExpr (Edit.put tree (h.start + 8) (source.byte (h.start + 8)))

def changed : File := mixed_isa_tree%

-- Change a padding byte after the string table. The target still decodes.
def unmasked : File := Edit.put changed (changed.size - 1) 1

example : Runtime.discover unmasked = some ⟨⟨0x80000000,0x08000000⟩,[4,3,0]⟩ := by kernel_rfl

run_cmd do
  let some original ← Archive.find (mkCIdent ``tree) tree
    | throwError "Missing the original traversal"
  unless original.proof == ``M0.Reordered.traversal do
    throwError "Expected the plain traversal to take precedence"
  let some hit ← Archive.find (mkCIdent ``changed) changed
    | throwError "The guarded traversal should cover the changed ISA payloads"
  unless hit.kind == .fields && hit.proof == ``cache do
    throwError "Expected the guarded traversal, got {hit.proof}"
  if let some miss ← Archive.find (mkCIdent ``unmasked) unmasked then
    throwError "Incorrectly reused {miss.proof} after an unmasked edit"

private def library : Traversal.Library := traversal_library%

example : (library.derive image unmasked (FromFile.harts unmasked)).isSome = true :=
  by kernel_rfl

end M0.ISAFields
