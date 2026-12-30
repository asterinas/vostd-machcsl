import M0.Code.Project
import M0.Runtime.Kspace.Table.Dispatch.Spec
import M0.Runtime.Metadata.Steps

/-! Both branches of the tag test. The displacement of each call
is checked by executing AUIPC and JALR with the actual ELF offsets. -/
namespace M0.Runtime.Kspace.Table.Dispatch
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open PadIntegral (core literal branch)

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

def checked (s : State) := s.set 12 1

def called (s : State) :=
  let u := (((checked s).set 10 (s.regs.get 2 + 8)).set 12 level4).set 13 0
  (u.set 1 (PcRel.upper (rv_pc% KA.newKernelTable [23]) KA.tableClaim)).set 1 returnPC

def failed (s : State) :=
  let msg := (rv_pc% KA.newKernelTable [100]) + 0x20398
  let ptr := (rv_pc% KA.newKernelTable [101]) + 0x203bc
  let v := ((checked s).set 10 (errPC + 0x20000)).set 11 ((rv_pc% KA.newKernelTable [101]) + 0x20000)
  let u := (((v.set 10 msg).set 13 ptr).set 11 36).set 12 1
  (u.set 1 (PcRel.upper (rv_pc% KA.newKernelTable [106]) KA.allocFailure)).set 1
    (rv_pc% KA.newKernelTable [108])

variable {s : State} {hit : Bool}

theorem testRun (tag : s.regs.get 10 = if hit then 1 else 0) :
    Early.run entry s test imageBank = some ((if hit then okPC else errPC),checked s) := by
  have cmp : bcond .BNE (s.regs.get 10) 1 = !hit := by rw [tag]; cases hit <;> rfl
  apply Instruction.link (ops := rv_ops% test) (by kernel_rfl)
  erw [literal 1,branch (dest := errPC) (!hit) (by decide +kernel) (by exact cmp) (by kernel_rfl)]
  cases hit <;> rfl

theorem claimRun (s : State) :
    Early.run okPC (checked s) claim imageBank = some (KA.tableClaim,called s) := by
  apply Instruction.link (ops := rv_ops% claim) (by kernel_rfl)
  erw [Steps.addi (s.regs.get 2 + 8),core 12 level4,literal 0,
    core 1 (PcRel.upper (rv_pc% KA.newKernelTable [23]) KA.tableClaim)]
  kernel_rfl

theorem failureRun (s : State) :
    Early.run errPC (checked s) failure imageBank = some (KA.allocFailure,failed s) := by
  apply Instruction.link (ops := rv_ops% failure) (by kernel_rfl)
  kernel_rfl

theorem run (tag : s.regs.get 10 = if hit then 1 else 0) :
    ∃ t, Early.run entry s (sites hit) imageBank = some (exitPC hit,t) ∧ Post s t hit := by
  cases hit
  · refine ⟨failed s,Early.run_chain (testRun (hit := false) tag) (failureRun s),
      rfl,?_,by simp,fun _ => ⟨rfl,rfl⟩⟩
    intro k hk
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
    obtain ⟨a,b,c,d,e⟩ := hk
    simp only [failed,checked,State.set,RegMap.get,RegMap.set,ite_eq_right a,
      ite_eq_right b,ite_eq_right c,ite_eq_right d,ite_eq_right e]
  refine ⟨called s,Early.run_chain (testRun (hit := true) tag) (claimRun s),
    rfl,?_,fun _ => ⟨rfl,rfl,rfl,rfl,rfl⟩,by simp⟩
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
  obtain ⟨a,b,_,d,e⟩ := hk
  simp only [called,checked,State.set,RegMap.get,RegMap.set,ite_eq_right a,
    ite_eq_right b,ite_eq_right d,ite_eq_right e]

end M0.Runtime.Kspace.Table.Dispatch
