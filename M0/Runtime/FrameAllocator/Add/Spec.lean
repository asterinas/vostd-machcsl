import M0.Runtime.FrameAllocator.Add.Code
import M0.Runtime.FrameAllocator.Feed.Globals
import M0.Runtime.Metadata.Callee

/-! The prologue and the atomic counter update need no bound on the
length. The subsequent paging checks will require an aligned range. -/
namespace M0.Runtime.FrameAllocator.Add
open MachCSL M0.Early Allocation Metadata Iris
open Report (Word)
open Borrow.Walk (StackSpace)

def sp := Take.stack + (-128)
def counterVA := KA.cpuLocal + 0xa0

structure Ready (s : State) (lo bytes : PAddr) : Prop where
  spAt : s.regs.get 2 = Take.stack
  gp : s.regs.get 3 = KA.cpuLocal
  base : s.regs.get 11 = lo
  size : s.regs.get 12 = bytes
  space : StackSpace s.mem
  current : Word s.mem (KA.highPA KA.currentCpu) 4 0
  count : Has s.mem Feed.counter 8

structure Post (s t : State) (lo bytes : PAddr) : Prop where
  spAt : t.regs.get 2 = sp
  gp : t.regs.get 3 = KA.cpuLocal
  size : t.regs.get 8 = bytes
  base : t.regs.get 9 = lo
  address : t.regs.get 10 = counterVA
  arg : t.regs.get 11 = lo
  disabled : t.regs.get 18 = 0
  space : StackSpace t.mem
  saved : Callee.Saved sp s.regs t.mem
  count : ∃ old, Word s.mem Feed.counter 8 old ∧ Word t.mem Feed.counter 8 (bytes+old)
  trace : ∃ m, Writes s.mem m (physical (sp+24)) 104 ∧ Writes m t.mem Feed.counter 8

theorem Post.keep {s t : State} {lo bytes a n x} (h : Post s t lo bytes) (old : Word s.mem a n x)
    (stack : apart (physical (sp+24)) 104 a n := by decide +kernel)
    (counter : apart Feed.counter 8 a n := by decide +kernel) : Word t.mem a n x := by
  obtain ⟨_,save,inc⟩ := h.trace
  exact inc.keep (save.keep old stack) counter

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (lo bytes : PAddr) : Binary.Contract GF where
  entry := entry
  exitPC := exitPC
  code := rows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post s t lo bytes⌝ ∗ t.own cpu

end M0.Runtime.FrameAllocator.Add
