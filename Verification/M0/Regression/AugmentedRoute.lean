import Verification.M0.Library
import Verification.M0.Regression.ChildSource

/-! Insert a new sibling after the QEMU CPU and topology records.
The standard traversal alone does not cover it. One independent
child proof and the built-in patterns can be combined. -/
namespace M0.AugmentedRoute
open Lean MachCSL M0.Runtime M0.Runtime.Reloc Family M0.Regression M0.FileChecks M0.ConfigChecks
open M0.Artifact (image)
set_option maxRecDepth 65536
set_option maxHeartbeats 128000000

private def insertAtEnd (dt : File) (sibling : ByteArray) : Option File := do
  let t ← Fdt.parse dt
  let pos := t.children.foldl (fun j _ => Queries.nextChild dt j) (Queries.firstChild dt)
  let i := Fdt.word dt 8 + pos
  guard (Fdt.word dt i = 2)
  let raw := rawBytes dt
  let file := Binary.File.pack (raw.extract 0 i ++ sibling ++ raw.extract i raw.size)
  return Edit.write (Edit.write (Edit.write file 4 4 file.size)
    12 4 (Fdt.word dt 12 + sibling.size)) 36 4 (Fdt.word dt 36 + sibling.size)

elab "augmented_tree%" : term => do
  let some f := insertAtEnd dt1 (nodeBytes "thermal-control@4312" ByteArray.empty)
    | throwError "expected /cpus children"
  return fileExpr f

def tree : File := augmented_tree%
def library : Traversal.Library := traversal_library%

def traversal := (library.derive image tree 1).get (by kernel_rfl)

example : Runtime.discover tree = Runtime.discover dt1 := by decide +kernel
example : traversal.route.children.items.length = 3 := by kernel_rfl
example : Pattern.covered image tree (FromFile.route tree).children.items true = false :=
  by kernel_rfl

end M0.AugmentedRoute
