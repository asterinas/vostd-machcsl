import M0.Runtime.Reloc.Family.Checks
import M0.Runtime.Reloc.VirtRoute
import Lean

/-! Untrusted generators for the optional ELF checks. Each returned term
is a witness. The kernel checks the runs, cursors and postconditions. -/

namespace M0.Runtime.Reloc
open Lean MachCSL

deriving instance Lean.ToExpr for Child.Step
deriving instance Lean.ToExpr for Child.Kind
deriving instance Lean.ToExpr for Child.Item
deriving instance Lean.ToExpr for Child.Schedule
deriving instance Lean.ToExpr for Child.Route

def proposeRoute (img : Image) (dt : File) : Elab.Term.TermElabM Lean.Expr := do
  let some route := Child.Route.propose img dt
    | throwError "could not locate /cpus or traverse its children in the linked image"
  logInfo m!"proposed /cpus at {route.children.parent}, {route.children.items.length} children"
  return toExpr route

deriving instance Lean.ToExpr for Value
deriving instance Lean.ToExpr for Cell
deriving instance Lean.ToExpr for Cut

/- The generator proposes a complete symbolic state every 1,200 blocks.
It may stop early or produce a wrong state. The equality at each cut
and the postcondition at each return are checked in the kernel. -/
section
variable [Runtime.Stack.Window]

def proposeCuts (mask : Family.Mask) (d : Data) (start : Cut) (stop : PAddr) : Elab.Term.TermElabM Lean.Expr := do
  let mut steps := 0
  let mut pc := start.pc
  let mut state := start.model
  let mut parts := #[]
  for i in [:200000] do
    let some (dest,t) := Family.step mask d pc state
      | throwError "unsupported operation or a load overlapping a protected DTB payload in block {i} at {pc}"
    state := t
    pc := dest
    steps := steps + 1
    if steps == 1200 || pc == stop then
      parts := parts.push (steps, Cut.freeze pc state)
      steps := 0
    if pc == stop then
      logInfo m!"proposed {i+1} blocks in {parts.size} chunks to {pc}"
      return toExpr parts.toList
  throwError "did not reach {stop} within 200000 blocks"

end

end M0.Runtime.Reloc
