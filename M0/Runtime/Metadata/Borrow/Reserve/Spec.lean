import M0.Runtime.Metadata.Borrow.Reserve.Code
import M0.Runtime.Metadata.Borrow.Setup.Spec

/-! Before the tracking interval is published, allocations are served
by the early allocator. The AMO takes a previously free lock. -/
namespace M0.Runtime.Metadata.Borrow.Reserve
open MachCSL M0.Early Allocation Iris Iris.BI
open Report (Word alloc)

def tracking := physical (Setup.info + 0x7f0)

structure Ready (s : State) : Prop where
  info : s.regs.get 9 = Setup.info
  allocator : s.regs.get 21 = KA.allocator
  one : s.regs.get 25 = 1
  untracked : Word s.mem tracking 8 0
  free : Word s.mem alloc 4 0
  active : Word s.mem (alloc+8) 8 1

structure Post (s t : State) : Prop where
  regs : t.regs = s.regs.set 10 1
  mem : t.mem = put alloc 4 1 s.mem
  held : Word t.mem alloc 4 1
  allocator : t.regs.get 21 = KA.allocator
  writes : Writes s.mem t.mem alloc 4

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (l : Level := .root) : Binary.Contract GF where
  entry := request l
  exitPC := lowPC l
  code := rowsAt l
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post s t⌝ ∗ t.own cpu

end M0.Runtime.Metadata.Borrow.Reserve
