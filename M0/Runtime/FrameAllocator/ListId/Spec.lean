import M0.Runtime.FrameAllocator.ListId.Code
import M0.Runtime.Metadata.Borrow.Cells

namespace M0.Runtime.FrameAllocator.ListId
open MachCSL M0.Bare M0.Early Allocation Metadata.Borrow Iris
open Report (Word)

def counter := listIdPA
def address := KA.numCpus + 8
def bound : PAddr := 0x7ffffffffffffffe

structure Post (s t : State) (id : PAddr) : Prop where
  old : t.regs.get 12 = id
  keeps (i : Reg) (h : i ∉ [12,13] := by decide) : t.regs.get i = s.regs.get i
  count : Word t.mem counter 8 (id+1)
  writes : Writes s.mem t.mem counter 8

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (q : Phase) (s : State) (id : PAddr) : Binary.Contract GF where
  entry := entry q
  exitPC := exitPC q
  code := rows q
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post s t id⌝ ∗ t.own cpu

end M0.Runtime.FrameAllocator.ListId
