import M0.Certificates.Family.Traversal.Derive
import Lean

/-! Discover checked traversal code by its type. A declaration name,
an import order or a serialized lookup result cannot establish a hit.
Each selected proof is passed to the ordinary typed library constructor. -/
namespace M0.FileChecks
open Lean Elab MachCSL M0.Runtime M0.Runtime.Reloc Family

namespace Archive

structure Shapes where
  memory : Array Name := #[]
  entry : Array Name := #[]
  child : Array Name := #[]

/-- Skip internal auxiliary lemmas and polymorphic proof builders.
Only closed proofs of an instruction check at the actual call site apply. -/
def shapes (env : Environment) : Shapes := Id.run do
  let mut out : Shapes := {}
  for (k,c) in env.constants do
    let .thmInfo t := c | continue
    let some (_,lhs,rhs) := t.type.eq? | continue
    unless rhs.isConstOf ``Bool.true do continue
    if k.isInternal || isPrivateName k || !t.levelParams.isEmpty then continue
    if lhs.isAppOf ``Pattern.LookupShape.ramCode then
      out := {out with memory := out.memory.push k}
    else if lhs.isAppOf ``Pattern.LookupShape.cpuCode then
      out := {out with entry := out.entry.push k}
    else if lhs.isAppOf ``Pattern.ChildShape.checked &&
        lhs.appArg! == mkApp (mkConst ``Child.counting) (mkConst ``Bool.false) then
      out := {out with child := out.child.push k}
  return out

def permitted [Monad m] [MonadEnv m] (allowed : Array Name) (k : Name) :
    m Bool := do
  return (← collectAxioms k).all fun n => n != ``sorryAx && allowed.contains n

private def library : Term.TermElabM Lean.Expr := do
  let entries := shapes (← getEnv)
  let allowed ← collectAxioms ``Family.advance
  let names (xs : Array Name) := (xs.qsort Name.quickLt).filterM (permitted allowed)
  let ms ← (← names entries.memory).mapM fun h => `(⟨_, $(mkCIdent h)⟩)
  let es ← (← names entries.entry).mapM fun h => `(⟨_, $(mkCIdent h)⟩)
  let bs ← (← names entries.child).mapM fun h => `(Traversal.Body.of $(mkCIdent h))
  logInfo m!"Found {ms.size} RAM searches, {es.size} CPU searches and {bs.size} child proofs"
  Term.elabTermEnsuringType
    (← `({memories := [$ms,*], entries := [$es,*], bodies := [$bs,*]}))
    (some (mkConst ``Traversal.Library))

end Archive

elab "traversal_library%" : term => Archive.library

end M0.FileChecks
