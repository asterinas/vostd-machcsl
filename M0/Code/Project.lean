import M0.Code.Block
import MachCSL.Tactic.Code

/-! Expose short linked blocks to symbolic execution without transcribing
their operands a second time. Each user proves the projection equation
with kernel reduction before applying `Instruction.link`. -/
namespace M0.Early

open Lean Meta Elab Term MachCSL.Tactic in
elab "rv_ops% " xs:term:max : term => do
  let sites ← elabTermEnsuringType xs (mkApp (mkConst ``List [.zero]) (mkConst ``Site))
  let projection ← mkAppM ``List.map #[mkConst ``Site.instruction, ← instantiateMVars sites]
  operands projection

end M0.Early
