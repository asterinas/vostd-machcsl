import MachCSL.Tactic.Code
import Verification.M0.Image

/-! Read the file represented by a closed Lean term for a proposal.
Every generated proof is checked against the original term. -/
namespace M0.FileChecks
open Lean

def embedded (src : Syntax) : Elab.Term.TermElabM File := do
  let file ← Elab.Term.elabTermEnsuringType src (some (mkConst ``MachCSL.Binary.File))
  let size ← MachCSL.Tactic.closedNat (mkApp (mkConst ``MachCSL.Binary.File.size) file)
  let mut xs ← MachCSL.Tactic.closedWHNF (mkApp (mkConst ``MachCSL.Binary.File.chunks) file)
  let mut chunks := #[]
  while xs.isAppOf ``List.cons do
    chunks := chunks.push (← MachCSL.Tactic.closedNat xs.getAppArgs[1]!)
    xs ← MachCSL.Tactic.closedWHNF xs.appArg!
  unless xs.isAppOf ``List.nil do throwError "expected an embedded device tree"
  return ⟨size,chunks.toList⟩

end M0.FileChecks
