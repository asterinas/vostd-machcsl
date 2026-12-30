import Verification.M0.Regression.AugmentedRoute
import M0.Certificates.Family.Processors
import M0.Certificates.Family.Resources

/-! Compose a variable-length controller property, additional siblings,
and changed hardware fields. No new search or iterator proof is supplied. -/
namespace M0.CombinedRoute
open Lean MachCSL M0.Runtime M0.Runtime.Reloc Family M0.Regression
open M0.Artifact (image)
open M0.AugmentedRoute (library)

set_option maxRecDepth 65536
set_option maxHeartbeats 128000000

private def resize (dt : File) (compatible : ByteArray) (extra : List String) :
    Option File := do
  let t ← Fdt.parse dt
  let start := Fdt.word dt 8
  let first := Queries.firstChild dt
  let base := start + first
  let stop := start + t.children.foldl (fun j _ => Queries.nextChild dt j) first
  guard (Fdt.word dt (base+348) = 3 ∧ Fdt.word dt stop = 2)
  let suffix := Pattern.controllerEnd dt base - 24
  guard (base+360 ≤ suffix ∧ suffix ≤ stop)
  let raw := rawBytes dt
  let pad := ByteArray.mk (Array.replicate (Fdt.align4 compatible.size-compatible.size) 0)
  let nodes := extra.foldl (fun xs label => xs ++ nodeBytes label ByteArray.empty) ByteArray.empty
  let file := Binary.File.pack (raw.extract 0 (base+352) ++ word compatible.size ++
    raw.extract (base+356) (base+360) ++ compatible ++ pad ++ raw.extract suffix stop ++
    nodes ++ raw.extract stop raw.size)
  return Edit.write (Edit.write (Edit.write file 4 4 file.size)
    12 4 (Fdt.word dt 12 + file.size - dt.size)) 36 4 (Fdt.word dt 36 + file.size - dt.size)

elab "combined_tree%" : term => do
  let compatible := "vendor,interrupt-controller".toUTF8.push 0 ++ "vendor,cpu-intc-v3".toUTF8.push 0
  let some dt := resize AugmentedRoute.tree compatible
    ["thermal-control@9080","thermal-control@2230","thermal-control@4117"]
    | throwError "missing controller or sibling boundary"
  let some changed := (withId dt 0 13).bind (withTimebase · 12000000)
    | throwError "missing hart or timebase"
  return fileExpr (withBank changed ⟨0x80000000,2^39⟩)

def tree : File := combined_tree%
def traversal := (library.derive image tree 1).get (by kernel_rfl)

example : tree.size = AugmentedRoute.tree.size + 128 := by kernel_rfl
example : Runtime.discover tree = some ⟨⟨0x80000000,2^39⟩,[13]⟩ := by kernel_rfl
example : traversal.route.children.items.length = 6 := by kernel_rfl

end M0.CombinedRoute
