import M0.Runtime.Kspace.Pool.Balance.Unlocked.Spec
import M0.Runtime.Kspace.Pool.Balance.Proof

/-! Select the cached total before calculating the share. The rest of
the size test is the same instruction path as with a held lock. -/
namespace M0.Runtime.Kspace.Pool.Balance.Unlocked
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Metadata Metadata.Borrow
open PadIntegral (load literal branch core)

set_option maxHeartbeats 2400000
set_option maxRecDepth 65536
variable {s t : State} {p : Inputs}

theorem loadRun (h : Ready s p) :
    Early.run entry s loadSites imageBank = some (divPC,loaded s p) := by
  have address : PcRel.upper (rv_pc% KA.poolBalance [8]) KA.numCpus +
      (PcRel.lo12 (rv_pc% KA.poolBalance [8]) KA.numCpus).signExtend 64 = KA.numCpus :=
    by decide +kernel
  have cached : PcRel.upper samplePC KA.globalPoolSize +
      (PcRel.lo12 samplePC KA.globalPoolSize).signExtend 64 = KA.globalPoolSize :=
    by decide +kernel
  have skip : bcond .BNE (p.flag.setWidth 64) 2 = false := by rw [h.free]; rfl
  have cpu : bcond .BEQ (p.cpus.setWidth 64) 0 = false := by simp [bcond]; exact h.positive
  apply Instruction.link (ops := rv_ops% loadSites) (by kernel_rfl)
  erw [load (op := .lbu) (x := p.flag) h.tag (by
      change s.regs.get 11 + 8 = p.cell + 8
      rw [h.slot]),literal 2,
    branch (dest := guardPC) false (by decide +kernel) (by exact skip) (by kernel_rfl),
    core 12 (PcRel.upper samplePC KA.globalPoolSize),
    load (op := .ld) (x := p.total) h.amount (by exact cached),Steps.jump countStartPC,
    core 14 (PcRel.upper (rv_pc% KA.poolBalance [8]) KA.numCpus),
    load (op := .lwu) (x := p.cpus) h.count (by exact address),
    branch (dest := rv_pc% KA.poolBalance [188]) false (by decide +kernel)
      (by exact cpu) (by kernel_rfl)]
  simp only [loaded,State.set,RegMap.set_set_same]
  erw [RegMap.set_set_same,RegMap.set_set_same,RegMap.set_set_same]
  rfl

theorem finish (h : Ready s p) (stay : p.move = none) :
    ∃ t xs, xs ⊆ afterSites ∧
      Early.run testPC (divided s p) xs imageBank = some (jumpPc (s.regs.get 1),t) ∧
      Post s t p := by
  obtain ⟨d,step,_⟩ := chooseAt h.pool h.available
  rw [ite_eq_left stay] at step
  have exit : jumpPc ((sized s p d).regs.get 1) = jumpPc (s.regs.get 1) := by cases d <;> rfl
  have run := run_chain step (retRun _)
  rw [exit] at run
  have sub : test ++ choice d ++ ret ⊆ afterSites := by
    cases d <;> intro i hi <;>
      simp only [afterSites,choice,List.mem_append,ite_true,Bool.false_eq_true,ite_false] at hi ⊢ <;> grind
  refine ⟨_,_,sub,run,postOf (List.Subset.trans sub ?_) ?_ (by cases d <;> rfl) (by simp [stay])⟩
  · intro i hi
    simp only [afterSites,after,List.mem_append] at hi ⊢
    grind
  rwa [Inputs.exitPC,stay]

theorem bypassRun (h : Caller s p) (post : Post s t p) :
    Early.run Release.entry t bypass imageBank =
      some (Return.entry,(t.set 10 2).set 11 2) := by
  have tag : PadIntegral.Read imageBank t.mem (t.regs.get 2 + 8) 1 2 := by
    rw [post.mem,post.keeps 2 (by decide),h.stack,← h.free]
    exact h.tag
  apply Instruction.link (ops := rv_ops% bypass) (by kernel_rfl)
  erw [load (op := .lbu) (x := 2) tag,literal 2,
    branch (dest := Release.publishPC) false (by decide +kernel) (by rfl) (by kernel_rfl),
    Steps.jump Return.entry]
  rfl

theorem skipped (post : Post s t p) (stay : p.move = none) :
    Post s ((t.set 10 2).set 11 2) p := by
  refine ⟨post.mem,?_,by simp [stay]⟩
  intro k hk
  have a : k ≠ 10 := fun eq => hk (by rw [eq]; decide)
  have b : k ≠ 11 := fun eq => hk (by rw [eq]; decide)
  simpa only [State.set,RegMap.get,RegMap.set,ite_eq_right a,ite_eq_right b] using post.keeps k hk

end M0.Runtime.Kspace.Pool.Balance.Unlocked
