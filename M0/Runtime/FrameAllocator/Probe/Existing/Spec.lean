import M0.Runtime.FrameAllocator.Probe.Existing.Code
import M0.Runtime.FrameAllocator.Probe.Spec

namespace M0.Runtime.FrameAllocator.Probe.Existing
open MachCSL M0.Early Allocation Iris
open Report (Word)

structure Ready (b : BootConfig) (s : State) (lo : PAddr) (k : Nat) (id : PAddr) : Prop
    extends Search b s lo k id where
  current : Word s.mem (field k) 8 id
  nonzero : id ≠ 0

structure Post (s t : State) : Prop where
  keeps : Keeps s t
  writes : Writes s.mem t.mem (physical Insert.dst) 16

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (b : BootConfig) (s : State) (lo : PAddr) (k : Nat) :
    Binary.Contract GF where
  entry := Probe.entry
  exitPC := Probe.exitPC
  code := route b lo k
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post s t⌝ ∗ t.own cpu

end M0.Runtime.FrameAllocator.Probe.Existing
