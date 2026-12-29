import M0.Code.Instruction
import MachCSL.Tactic.Code

/-! Instruction-relative steps from a named checkpoint inside a function.
Keep the left operand in the elaborated term so local execution lemmas can
rewrite the checkpoint. Layout hints never discharge a fetch obligation. -/

namespace M0.Instruction
open Lean Meta Elab Term MachCSL.Tactic

/-- Follow definitions of concrete PCs, never arbitrary terms with data
dependencies. An alias can be a symbol, another PC or a PC plus a constant. -/
private partial def owner (e : Expr) : MetaM Name := do
  let e := e.consumeMData
  if e.isAppOfArity ``HAdd.hAdd 6 then
    return ← owner e.appFn!.appArg!
  let .const name _ := e | throwError "expected a named PC, got {e}"
  if (← getEnv).contains (name ++ `widths) then return name
  owner (← getConstInfoDefn name).value

/-- Advance a named PC by a number of 16/32-bit instructions in its symbol. -/
elab "rv_next% " pc:ident "[" i:num "]" : term => do
  let addr ← address pc
  let name ← owner (← elabTerm pc none)
  let base ← closedNat (← mkAppM ``BitVec.toNat #[mkConst name])
  let .lit (.strVal widths) := (← getConstInfoDefn (name ++ `widths)).value
    | throwErrorAt pc "expected generated widths for {name}"
  let some pos := offsets widths | throwErrorAt pc "invalid widths for {name}"
  let some start := pos.findIdx? (fun off => base + off == addr)
    | throwErrorAt pc "not an instruction boundary in {name}"
  let some stop := pos[start + i.getNat]? | throwErrorAt i "past the end of {name}"
  let n := Syntax.mkNumLit (toString (base + stop - addr))
  elabTerm (← `($pc + $n:num)) (some (mkApp (mkConst ``BitVec) (mkRawNatLit 64)))

end M0.Instruction
