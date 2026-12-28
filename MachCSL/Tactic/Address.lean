import MachCSL.Tactic.Code

/-! Normalize a closed linker expression to the same literal form as
the operands emitted by the decoder. Useful at large proof boundaries
where repeated reduction of nested 64-bit arithmetic exhausts the stack. -/
namespace MachCSL.Tactic
open Lean Elab Term

elab "link_addr% " "(" t:term ")" : term =>
  return toExpr (BitVec.ofNat 64 (← address t))

end MachCSL.Tactic
