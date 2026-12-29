import M0.Code.Instruction
import MachCSL.Tactic.Relocate

/-! A relocated path can start inside a symbol. Use instruction indices
for its source, destination anchor and each half-open range. The binary
relocation rule still checks every decoded row. -/

namespace M0.Instruction
open Lean

macro "rv_move% " cache:ident "(" sym:ident "[" start:num "]" " => " dst:term ")"
    "[" args:num,+ "]" : term => do
  let mut offsets := #[]
  for i in args.getElems do
    if i.getNat < start.getNat then Macro.throwErrorAt i "index precedes the relocation base"
    offsets := offsets.push (← `((rv_pc% $sym [$i]) - (rv_pc% $sym [$start])))
  `(rv_reloc% $cache ((rv_pc% $sym [$start]) => $dst) [$offsets,*])

end M0.Instruction
