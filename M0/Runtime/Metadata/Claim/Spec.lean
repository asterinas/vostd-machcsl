import M0.Runtime.Metadata.Claim.Code
import M0.Runtime.Metadata.Claim.Dynamic
import M0.Runtime.Allocation.Memory

/-! A slot in the initial state has all bits set. Retrying the SC can
repeat forever. A return from this contract claims the slot with zero. -/
namespace M0.Runtime.Metadata.Claim
open MachCSL M0.Early M0.Mapped Allocation Iris

structure Ready (k : Kind) (s : State) (va pa : PAddr) : Prop where
  address : s.regs.get (src k) = va
  expectedValue : s.regs.get (expected k) = -1
  word : Report.Word s.mem pa 8 (-1)

structure Post (k : Kind) (s t : State) (pa : PAddr) : Prop where
  regs : t.regs = (s.regs.set (old k) (-1)).set (result k) 0
  mem : t.mem = put pa 8 0 s.mem

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (k : Kind) (s : State) (pa : PAddr) : Binary.Contract GF where
  entry := entry k
  exitPC := exitPC k
  code := rows k
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post k s t pa⌝ ∗ t.own cpu

end M0.Runtime.Metadata.Claim
