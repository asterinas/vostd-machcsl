import M0.Certificates.Family.Traversal.Fields.Spec
import Verification.M0.Regression.Reordered

/-! Keep the same shape but change an ISA byte in every CPU record.
The guarded execution checks the source once without inspecting any
byte of any ISA payload, even for noncanonical reordered siblings. -/
namespace M0.ISAFields
open Lean MachCSL M0.Runtime M0.Runtime.Reloc Family M0.Regression
open M0.Artifact (image)
open M0.Reordered (tree route)
open Traversal.Fields

set_option maxRecDepth 65536
set_option maxHeartbeats 128000000

def changeISA (dt : File) : File :=
  (isa dt).foldl (fun f h => Edit.put f (h.start + 8) 120) dt

elab "changed_isa_tree%" : term => return fileExpr (changeISA tree)

def source : File := changed_isa_tree%
def slots := isa source

private theorem memoryOK :
    memory image source slots M0.Reordered.traversal.memoryBlocks = true := by kernel_rfl
private theorem enterOK : processors image source slots route = true := by kernel_rfl
private theorem childrenOK : children image source slots route.children.items true = true := by kernel_rfl

def cache : Traversal.Fields.Cache image source slots :=
  ⟨_,route,memoryOK,enterOK,childrenOK⟩

end M0.ISAFields
