import M0.Code.Advance
import M0.Code.Project
import M0.Layout.PcRel
import M0.Runtime.FrameAllocator.Current.Spec
import M0.Runtime.Metadata.Steps

/-! The linked base and the linked CURRENT_CPU slot are materialized
independently. The difference is added to the actual gp before LW. -/
namespace M0.Runtime.FrameAllocator.Current
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata
open PadIntegral (move core load jump)
open Borrow.Segment (add)

set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

def ops : List Instruction := rv_ops% sites

theorem decoded : sites.map Site.instruction = ops := by kernel_rfl

def result (r : RegMap) (id : BitVec 32) : RegMap :=
  let q := ((r.set 10 0).set 10 (r.get 3)).set 11 (PcRel.upper (rv_next% addressPC [1]) KA.cpuLocal)
  let q := ((q.set 12 (PcRel.upper (rv_next% addressPC [2]) KA.currentCpu)).set 11 KA.cpuLocal).set 12 KA.currentCpu
  ((q.set 12 (KA.currentCpu-KA.cpuLocal)).set 10 (address r)).set 10 (id.signExtend 64)

theorem run {s : State} {ra : PAddr} {id : BitVec 32} (h : Ready s ra id) :
    ∃ t, Early.run addressPC (s.set 10 0) sites imageBank = some (ra,t) ∧ Post s t id := by
  refine ⟨⟨result s.regs id,s.mem⟩,?_,rfl,?_,rfl⟩
  · apply Instruction.link decoded
    unfold ops
    erw [move (s.regs.get 3),core 11 (PcRel.upper (rv_next% addressPC [1]) KA.cpuLocal),
      core 12 (PcRel.upper (rv_next% addressPC [2]) KA.currentCpu),
      Steps.addi KA.cpuLocal
      (by change PcRel.upper (rv_next% addressPC [1]) KA.cpuLocal +
        BitVec.signExtend 64 (PcRel.lo12 (rv_next% addressPC [1]) KA.cpuLocal) = _; decide +kernel),
      Steps.addi KA.currentCpu
      (by change PcRel.upper (rv_next% addressPC [2]) KA.currentCpu +
        BitVec.signExtend 64 (PcRel.lo12 (rv_next% addressPC [2]) KA.currentCpu) = _; decide +kernel),
      Steps.sub (KA.currentCpu-KA.cpuLocal),
      add (address s.regs),load (op := .lw) h.slot (by
        change address s.regs + 0 = _
        exact BitVec.add_zero _),
      jump (dest := ra) (by change jumpPc (s.regs.get 1) = _; rw [h.ret,h.even])]
    rfl
  intro k diff
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at diff
  obtain ⟨a,b,c⟩ := diff
  simp only [result,RegMap.get,RegMap.set,ite_eq_right a,ite_eq_right b,ite_eq_right c]

end M0.Runtime.FrameAllocator.Current
