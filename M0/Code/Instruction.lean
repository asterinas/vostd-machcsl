import Lean

/-! Function-relative instruction positions for the linked M0 program.
The generated width strings are location hints. They are eliminated during
elaboration. Every selected row still needs a decode and an ELF fetch proof. -/

namespace M0.Instruction
open Lean Elab Term

/-- Byte offsets at all boundaries, including the exclusive end. -/
def offsets (widths : String) : Option (Array Nat) := do
  let mut pos := #[0]
  for c in widths.toList do
    let n ← match c with
      | '2' => some 2
      | '4' => some 4
      | _ => none
    pos := pos.push (pos.back! + n)
  return pos

/-- Zero-based instruction number in an ELF symbol, or its end marker.
Expansion is just symbol plus offset, also for compressed instructions. -/
elab "rv_pc% " sym:ident "[" i:num "]" : term => do
  let .const name _ ← elabTerm sym none | throwErrorAt sym "expected a symbol"
  let table ← getConstInfoDefn (name ++ `widths)
  let .lit (.strVal widths) := table.value
    | throwErrorAt sym "expected generated widths for {name}"
  let some pos := offsets widths | throwErrorAt sym "invalid instruction widths for {name}"
  let some off := pos[i.getNat]? | throwErrorAt i "instruction outside {name}"
  if off == 0 then return mkConst name
  let n := Syntax.mkNumLit (toString off)
  elabTerm (← `($sym + $n:num)) (some (mkApp (mkConst ``BitVec) (mkNatLit 64)))

end M0.Instruction
