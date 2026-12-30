import M0.Certificates.Family.Traversal.Profile
import Verification.M0.Regression.ChildTarget

/-! Change the order of CPU slots and non-CPU siblings, move both tables
again and rename unrelated keys. Four prior bodies suffice for five
children. Recheck each call's return against the relocated file. -/
namespace M0.Reordered
open Lean MachCSL M0.Runtime M0.Runtime.Reloc Family M0.Regression M0.FileChecks
open M0.Artifact (image)

set_option maxRecDepth 65536
set_option maxHeartbeats 128000000

private def reorder (dt : File) (order : List Nat) : Option File := do
  let t ← Fdt.parse dt
  guard (order.mergeSort == List.range t.children.length)
  let raw := rawBytes dt
  let base := Fdt.word dt 8
  let mut pos := Queries.firstChild dt
  let mut out := raw.extract 0 (base+pos)
  let mut pieces := #[]
  for _ in t.children do
    let stop := Queries.nextChild dt pos
    guard (pos < stop)
    pieces := pieces.push (raw.extract (base+pos) (base+stop))
    pos := stop
  for i in order do
    let b ← pieces[i]?
    out := out ++ b
  return Binary.File.pack (out ++ raw.extract (base+pos) raw.size)

elab "reordered_tree%" : term => do
  let src := Independent.encode 1 true none [3,4] true 104
    ⟨"custom","dma","thermal-control@7111"⟩
  let some f := reorder (Binary.File.pack src) [1,0,2,4,3]
    | throwError "Expected five complete child records"
  return fileExpr f

def tree : File := reordered_tree%
def route : Child.Route := traversal_route% tree

open IndependentSource in
def profile : Traversal.Profile :=
  .of memoryProofChecked enterProofChecked
    [.of IndependentTarget.walkProofStep0Checked,.of walkProofStep0Checked,
     .of walkProofStep1Checked,.of walkProofStep2Checked]

def traversal : Family.Traversal image tree 3 :=
  profile.traversal (r := route) (by kernel_rfl)

example : Runtime.discover tree = some ⟨⟨0x80000000,0x08000000⟩,[4,3,0]⟩ := by kernel_rfl
example : profile.accepts image tree route 2 = false := by kernel_rfl
example : Traversal.Profile.covers profile.bodies.tail image tree route.children.items true =
    false := by kernel_rfl

end M0.Reordered
