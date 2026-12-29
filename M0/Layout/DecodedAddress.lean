import M0.Layout.AddressPair
import MachCSL.Tactic.Address

/-! Read the anonymous data pointer materialized by AUIPC and ADDI.
The two PCs are explicit because register allocation can interleave
unrelated instructions. The execution proof checks the decoded operands
and the data flow between the instructions against the loaded ELF. -/
namespace M0.Mapped.AddressPair

macro "rv_addr% " c:ident "[" hi:term "," lo:term "]" : term =>
  `(link_addr% (target ⟨rv_row% $c [$hi], rv_row% $c [$lo]⟩ $hi))

end M0.Mapped.AddressPair
