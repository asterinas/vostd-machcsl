import M0.Runtime.FrameAllocator.Current.Code
import M0.Runtime.Init.CpuLocal.Address
import M0.Runtime.PadIntegral.Steps
import M0.Runtime.Allocation.Fields

/-! The CPU-local slot is selected by gp. The returned 32-bit identifier
is sign extended. No choice of calling CPU is built into this contract. -/
namespace M0.Runtime.FrameAllocator.Current
open MachCSL M0.Early M0.Mapped Allocation Iris

def address (r : RegMap) := CpuLocal.address (r.get 3) KA.cpuLocal KA.currentCpu

structure Ready (s : State) (ra : PAddr) (id : BitVec 32) : Prop where
  ret : s.regs.get 1 = ra
  even : jumpPc ra = ra
  slot : PadIntegral.Read imageBank s.mem (address s.regs) 4 id

structure Post (s t : State) (id : BitVec 32) : Prop where
  value : t.regs.get 10 = id.signExtend 64
  keeps : ∀ k : BitVec 5, k ∉ [10,11,12] → t.regs.get k = s.regs.get k
  mem : t.mem = s.mem

theorem primary {s : State} {ra : PAddr} (ret : s.regs.get 1 = ra)
    (even : jumpPc ra = ra) (gp : s.regs.get 3 = KA.cpuLocal)
    (slot : Report.Word s.mem (KA.highPA KA.currentCpu) 4 0) : Ready s ra 0 := by
  refine ⟨ret,even,?_⟩
  rw [address,gp,CpuLocal.primary]
  exact ⟨by decide +kernel,slot⟩

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (ra : PAddr) (id : BitVec 32) : Binary.Contract GF where
  entry := entry
  exitPC := ra
  code := rows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post s t id⌝ ∗ t.own cpu

end M0.Runtime.FrameAllocator.Current
