import Init

/-! Address arithmetic for an RV64 AUIPC followed by a signed 12-bit
displacement. A negative low part carries into the high immediate.
Callers check both operands and the final destination against the ELF. -/
namespace M0.PcRel

def hi20 (pc dst : BitVec 64) : BitVec 20 :=
  ((dst - pc) + 0x800).extractLsb' 12 20

def lo12 (pc dst : BitVec 64) : BitVec 12 :=
  (dst - pc).extractLsb' 0 12

def upper (pc dst : BitVec 64) : BitVec 64 :=
  pc + BitVec.signExtend 64 (hi20 pc dst ++ 0#12)

end M0.PcRel
