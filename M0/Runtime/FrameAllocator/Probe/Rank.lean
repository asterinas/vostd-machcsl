import M0.Code.Advance
import M0.Runtime.FrameAllocator.Probe.Spec
import M0.Runtime.Metadata.Steps

/-! Order zero uses the set base, orders 1 through 30 use a scaled
index, and order 31 goes straight to insertion. -/
namespace M0.Runtime.FrameAllocator.Probe
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Metadata Metadata.Borrow
open PadIntegral (branch literal)
open Allocation

set_option maxRecDepth 65536
set_option maxHeartbeats 1000000

variable {s t : State} {lo : PAddr} {k : Nat}

private def testOps := rv_ops% test
private def rankOps := rv_ops% rank
private def selectOps := rv_ops% selectPool

theorem comparisons (h : Inputs s lo k) :
    bcond .BNE (s.regs.get 18) 0 = decide (k ≠ 0) ∧
    bcond .BLTU 31 (s.regs.get 18) = false ∧
    bcond .BEQ (s.regs.get 18) 31 = decide (k = 31) := by
  rw [h.order]
  exact (by decide +kernel : ∀ i : Fin 32,
    bcond .BNE (BitVec.ofNat 64 i.val) 0 = decide (i.val ≠ 0) ∧
    bcond .BLTU 31 (BitVec.ofNat 64 i.val) = false ∧
    bcond .BEQ (BitVec.ofNat 64 i.val) 31 = decide (i.val = 31)) ⟨k,h.small⟩

theorem testRun (h : Inputs s lo k) :
    Early.run entry s test imageBank = some (if k ≠ 0 then rankPC else locatePC,s) := by
  apply Instruction.link (ops := testOps) (by kernel_rfl)
  unfold testOps
  erw [branch (dest := rankPC) (decide (k ≠ 0)) (by decide +kernel)
    (by exact (comparisons h).1) (by kernel_rfl)]
  simp only [decide_eq_true_eq]
  rfl

theorem rankRun (h : Inputs s lo k) :
    Early.run rankPC s rank imageBank = some (if k = 31 then exitPC else (rv_next% rankPC [3]),s.set 10 31) := by
  apply Instruction.link (ops := rankOps) (by kernel_rfl)
  unfold rankOps
  erw [literal 31,branch (dest := exitPC) false (by decide +kernel)
      (by exact (comparisons h).2.1) (by kernel_rfl),
    branch (dest := exitPC) (decide (k = 31)) (by decide +kernel)
      (by exact (comparisons h).2.2) (by kernel_rfl)]
  simp only [decide_eq_true_eq]
  rfl

theorem maxRun (h : Inputs s lo 31) :
    Early.run entry s maximal imageBank = some (exitPC,s.set 10 31) :=
  Early.run_chain (testRun h) (rankRun h)

def selected (s : State) (k : Nat) :=
  ((s.set 10 31).set 24 (BitVec.ofNat 64 k <<< 5)).set 8 (Buddy.buddyVA k)

theorem selectRun (h : Inputs s lo k) :
    Early.run (rv_next% rankPC [3]) (s.set 10 31) selectPool imageBank = some (locatePC,selected s k) := by
  have scaled : s.regs.get 18 <<< 5 = BitVec.ofNat 64 k <<< 5 := by rw [h.order]
  have pool : s.regs.get 27 + (BitVec.ofNat 64 k <<< 5) = Buddy.buddyVA k := by rw [h.set]; rfl
  apply Instruction.link (ops := selectOps) (by kernel_rfl)
  unfold selectOps Early.State.set
  erw [Segment.shl (BitVec.ofNat 64 k <<< 5) (by exact scaled),
    Segment.add (Buddy.buddyVA k) (by exact pool),Steps.jump locatePC]
  rfl

structure Selected (s t : State) (k : Nat) : Prop where
  mem : t.mem = s.mem
  keeps : Keeps s t
  list : t.regs.get 8 = Buddy.buddyVA k

theorem choose (h : Inputs s lo k) (small : k ≠ 31) :
    ∃ t, Early.run entry s (selectSites k) imageBank = some (locatePC,t) ∧ Selected s t k := by
  have go := testRun h
  by_cases zero : k = 0
  · subst k
    exact ⟨s,go,rfl,fun _ _ => rfl,h.pool⟩
  have pass := rankRun h
  rw [ite_eq_left zero] at go
  rw [ite_eq_right small] at pass
  rw [selectSites,ite_eq_right zero]
  refine ⟨_,Early.run_chain (Early.run_chain go pass) (selectRun h),rfl,?_,rfl⟩
  intro i hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl <;> rfl

end M0.Runtime.FrameAllocator.Probe
