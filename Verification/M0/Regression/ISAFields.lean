import Verification.M0.GuardedTraversal
import Verification.M0.Regression.Reordered

/-! Change an ISA byte in every CPU record and remove /chosen by
replacing its tokens with FDT_NOP. Register a traversal that reads
neither the ISA payloads nor the structure suffix. -/
namespace M0.ISAFields
open Lean MachCSL M0.Runtime M0.Runtime.Reloc Family M0.Regression
open M0.Reordered (tree)
open Traversal.Fields

set_option maxRecDepth 65536
set_option maxHeartbeats 128000000

def changeISA (dt : File) : File :=
  (isa dt).foldl (fun f h => Edit.put f (h.start + 8) 120) dt

elab "changed_isa_tree%" : term => do
  let dt := changeISA tree
  let some tail := afterBindings dt | throwError "Missing the structure suffix"
  let i := tail.start
  unless Fdt.word dt i == 1 && Fdt.cstr dt (i + 4) tail.size == some (Fdt.ascii "chosen") do
    throwError "Expected /chosen after the resource nodes"
  let some stop := Queries.skip dt (i + tail.size) i 0 (tail.size / 4)
    | throwError "Missing end of /chosen"
  return fileExpr ((List.range ((stop - i) / 4)).foldl
    (fun f j => Edit.write f (i + 4*j) 4 4) dt)

def source : File := changed_isa_tree%
def slots := isa source

check_guarded_traversal source as cache

end M0.ISAFields
