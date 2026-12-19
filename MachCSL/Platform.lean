import MachCSL.SimpAttr

namespace MachCSL

/-- Reference all-off PMP file used in hardware configuration proofs. -/
def bootPmpcfg : Vector (BitVec 8) 64 := Vector.replicate 64 0#8

def bootPmpaddr : Vector (BitVec 64) 64 := Vector.replicate 64 0#64

end MachCSL

namespace MachCSL

@[sail_facts] theorem bootPmpcfg_get (i : Nat) : bootPmpcfg[i]! = 0#8 := by
  unfold bootPmpcfg
  by_cases h : i < 64
  · simp [getElem!_pos, h]
  · simp [getElem!_neg, h]; rfl

@[sail_facts] theorem bootPmpaddr_get (i : Nat) : bootPmpaddr[i]! = 0#64 := by
  unfold bootPmpaddr
  by_cases h : i < 64
  · simp [getElem!_pos, h]
  · simp [getElem!_neg, h]; rfl

end MachCSL
