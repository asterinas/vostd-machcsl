import M0.Runtime.Kspace.Table.DirectMap.Forward.Boundary.Spec

/-! A 4 KiB advance can reach a 1 GiB boundary. With the original
level-three guard, two lower tags must then be cleared. The guard
payloads and the original lock level remain untouched. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Forward.Boundary.Double
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open PadIntegral (Read)

set_option maxRecDepth 65536
set_option maxHeartbeats 2600000

variable {s t u : State} {base sp start : PAddr}

structure Ready (s : State) (base sp start : PAddr) : Prop
    extends Forward.ReadyAt s base sp start .base (.large .third) where
  edge : Inside.index .base start = 0
  nextEdge : Check.shiftedLevel (.large .second) (advanceAt start .base) &&& 511 = 0
  active : Read imageBank s.mem base 8 1
  secondActive : Read imageBank s.mem (base+16) 8 1
  lowStack : (physical (sp + (-8))).toNat + 8 ≤ (physical base).toNat
  lowSecond : (physical base).toNat + 8 ≤ (physical (base+16)).toNat
  lowValue : (physical (base+16)).toNat + 8 ≤ (physical (base+80)).toNat
  lowLevel : (physical (base+80)).toNat + 8 ≤ (physical (base+104)).toNat
  lowCurrent : (physical (base+104)).toNat + 1 ≤ (physical (base+105)).toNat

structure Post (s t : State) (base sp start : PAddr) : Prop where
  stack : t.regs.get 2 = sp
  ra : t.regs.get 1 = s.regs.get 1
  value : Read imageBank t.mem (base + 80) 8 (advanceAt start .base)
  keeps : ∀ k : BitVec 5, k ∉ [1,2,5,11,12,13,14,15,16,17] → t.regs.get k = s.regs.get k
  edits : ∃ m n o p q, Writes s.mem m (physical (sp + (-8))) 8 ∧
    Writes m n (physical base) 8 ∧ Writes n o (physical (base+104)) 1 ∧
    Writes o p (physical (base+16)) 8 ∧ Writes p q (physical (base+104)) 1 ∧
    Writes q t.mem (physical (base+80)) 8
  empty : Read imageBank t.mem base 8 0
  secondEmpty : Read imageBank t.mem (base + 16) 8 0
  level : Read imageBank t.mem (base + 104) 1 3
  current : Read imageBank t.mem (base + 105) 1 3

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (base sp start : PAddr) : Binary.Contract GF where
  entry := entry
  exitPC := jumpPc (s.regs.get 1)
  code := Boundary.rows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post s t base sp start⌝ ∗ t.own cpu

end M0.Runtime.Kspace.Table.DirectMap.Forward.Boundary.Double
