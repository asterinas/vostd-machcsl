import M0.Certificates.Family.Queries
import Lean

/-! Emit candidate cut points from a file schedule. The generated list
is checked independently by Queries.reduce and Pattern.Sweep.push. -/
namespace M0.Runtime.Reloc
open Lean MachCSL Family.Queries

deriving instance Lean.ToExpr for Child.Step
deriving instance Lean.ToExpr for Child.Kind
deriving instance Lean.ToExpr for Child.Item
deriving instance Lean.ToExpr for Child.Schedule
deriving instance Lean.ToExpr for Child.Route
deriving instance Lean.ToExpr for Value
deriving instance Lean.ToExpr for Cell
deriving instance Lean.ToExpr for Cut

def proposeSearch (dt : File) [w : Stack.Window] (pick : Cut → Pattern.Sweep.SiteProof w)
    (d : Data) (start : Cut) (s : Search) : Elab.Term.TermElabM Lean.Expr := do
  let sizes := schedule dt s
  if sizes.isEmpty then throwError "unsupported CPU or topology layout"
  let mask := Family.scanMask dt
  let mut ps := #[]
  let mut c := start
  for n in sizes do
    let some t := Pattern.Sweep.advance pick dt mask d c n
      | throwError "cannot execute {n} blocks at {c.pc}"
    ps := ps.push (n,t)
    c := t
  logInfo m!"file schedule from {start.pc} to {c.pc} in {sizes.sum} blocks"
  return toExpr ps.toList

end M0.Runtime.Reloc
