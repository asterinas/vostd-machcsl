import M0.Runtime.Kspace.Table.AllocEntry.Failure.Spec
import M0.Code.Project
import M0.Layout.PcRel

/-! Every non-success discriminant takes the same branch. The panic
payload is assembled by the two AUIPC pairs in this call site. -/
namespace M0.Runtime.Kspace.Table.AllocEntry.Failure
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow

set_option maxRecDepth 65536
set_option maxHeartbeats 1600000

def failed (s : State) :=
  let v := ((s.set 12 1).set 10 (past + 0x26000)).set 11 ((rv_pc% KA.tableAllocEntry [102]) + 0x26000)
  let u := (((v.set 10 message).set 13 location).set 11 36).set 12 1
  (u.set 1 (PcRel.upper (rv_pc% KA.tableAllocEntry [107]) KA.allocFailure)).set 1 returnPC

variable {s : State}

theorem execute (miss : s.regs.get 10 ≠ 1) :
    Early.run allocReturn s sites imageBank = some (KA.allocFailure,failed s) := by
  have taken : bcond .BNE (s.regs.get 10) 1 = true := by simpa [bcond] using miss
  have go : Early.run allocReturn s test imageBank = some (past,s.set 12 1) := by
    apply Instruction.link (ops := rv_ops% test) (by kernel_rfl)
    erw [PadIntegral.literal 1,PadIntegral.branch (dest := past) true (by decide +kernel)
      (by exact taken) (by kernel_rfl)]
    rfl
  apply Early.run_chain go
  apply Instruction.link (ops := rv_ops% panic) (by kernel_rfl)
  kernel_rfl

theorem post (s : State) : Post s (failed s) := by
  refine ⟨⟨rfl,?_,by simp,fun _ => ⟨rfl,rfl⟩⟩,rfl,rfl,rfl⟩
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
  obtain ⟨a,b,c,d,e⟩ := hk
  simp only [failed,State.set,RegMap.get,RegMap.set,ite_eq_right a,
    ite_eq_right b,ite_eq_right c,ite_eq_right d,ite_eq_right e]

end M0.Runtime.Kspace.Table.AllocEntry.Failure
