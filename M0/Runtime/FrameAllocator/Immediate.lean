import MachCSL.Tactic.Code

/-! Recover a signed ADDI operand from the same Sail decode used to
select the instruction rule. Compressed instructions have already been
expanded. Each use still checks the registers and complete instruction
at the execution proof and the linked bytes at the ELF boundary. -/
namespace M0.Runtime.FrameAllocator
open Lean Meta Elab Term MachCSL.Binary MachCSL.Tactic

elab "rv_addi% " c:ident "[" pc:term "]" : term => do
  let cache ← elabTermEnsuringType c (some (mkConst ``Snapshot))
  let row ← rowOfWord (← wordAt cache (← address pc))
  let op ← closedWHNF (← mkAppM ``Row.op #[row])
  unless op.isAppOf ``Op.addi do throwErrorAt pc "expected an ADDI at {pc}"
  return op.appArg!

end M0.Runtime.FrameAllocator
