import M0.Runtime.Kspace.Table.DirectMap.Next.Spec

/-! Follow the two upper size tests or the final two-way choice. The
selector is defined for every unsigned length, including zero. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Next
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open PadIntegral (core move literal branch)

set_option maxRecDepth 65536
set_option maxHeartbeats 2600000

variable {s : State} {d : Nat} {n : PAddr}

def alternatives := test ++ (giga ++ ((small ++ fourth) ++ third))

def least (s : State) (n : PAddr) :=
  let flag : PAddr := if (0 : PAddr).ult (n >>> 21) then 1 else 0
  ((s.set 10 (n >>> 21)).set 15 flag).set 15 (flag+1)

def chosen (s : State) (n : PAddr) :=
  if n >>> 39 ≠ 0 then s.set 15 4 else
    let t := s.set 11 (n >>> 30)
    if n >>> 30 ≠ 0 then t.set 15 3 else least t n

private theorem taken (x : PAddr) : bcond .BNE x 0 = decide (x ≠ 0) := by
  by_cases eq : x = 0
  · subst x; decide
  rw [decide_eq_true eq]
  exact bne_iff_ne.mpr eq

theorem select (source : s.regs.get 10 = n) (upper : s.regs.get 12 = n >>> 39) :
    Route alternatives sizePC s setupPC (chosen s n) := by
  have wide : Early.run sizePC s test imageBank =
      some ((if n >>> 39 ≠ 0 then fourthPC else gigaPC),s) := by
    apply Instruction.link (ops := rv_ops% test) (by kernel_rfl)
    erw [branch (dest := fourthPC) (decide (n >>> 39 ≠ 0)) (by decide +kernel)
      (by change bcond .BNE (s.regs.get 12) 0 = _; rw [upper,taken]) (by kernel_rfl)]
    simp only [decide_eq_true_eq]
    rfl
  unfold alternatives chosen
  by_cases high : n >>> 39 ≠ 0
  · rw [ite_eq_left high] at wide ⊢
    have done : Early.run fourthPC s fourth imageBank = some (setupPC,s.set 15 4) := by
      apply Instruction.link (ops := rv_ops% fourth) (by kernel_rfl)
      erw [literal 4,Steps.jump setupPC]
      rfl
    exact (Route.exactRun wide).append (.right _ ((Route.right _ (.exactRun done)).left _))
  rw [ite_eq_right high] at wide ⊢
  let t := s.set 11 (n >>> 30)
  have large : Early.run gigaPC s giga imageBank =
      some ((if n >>> 30 ≠ 0 then thirdPC else smallPC),t) := by
    apply Instruction.link (ops := rv_ops% giga) (by kernel_rfl)
    erw [Segment.shr (n >>> 30) (by change s.regs.get 10 >>> 30 = _; rw [source]),
      branch (dest := thirdPC) (decide (n >>> 30 ≠ 0)) (by decide +kernel)
        (by exact taken (n >>> 30)) (by kernel_rfl)]
    simp only [decide_eq_true_eq]
    rfl
  by_cases mid : n >>> 30 ≠ 0
  · rw [ite_eq_left mid] at large
    have done : Early.run thirdPC t third imageBank = some (setupPC,t.set 15 3) := by
      apply Instruction.link (ops := rv_ops% third) (by kernel_rfl)
      erw [literal 3]
      rfl
    exact (Route.exactRun wide).append ((Route.exactRun large).append
      (.right _ (by simpa only [ite_eq_left mid] using Route.exactRun done)))
  rw [ite_eq_right mid] at large
  have done : Early.run smallPC t small imageBank = some (setupPC,least t n) := by
    let flag : PAddr := if (0 : PAddr).ult (n >>> 21) then 1 else 0
    apply Instruction.link (ops := rv_ops% small) (by kernel_rfl)
    erw [Segment.shr (n >>> 21) (by change s.regs.get 10 >>> 21 = _; rw [source]),
      Steps.alu flag,Steps.addi (flag+1),Steps.jump setupPC]
    rfl
  simp only [ite_eq_right mid]
  exact (Route.exactRun wide).append ((Route.exactRun large).append
    (((Route.exactRun done).left _).left _))

theorem tuned (s : State) (n : PAddr) :
    (chosen s n).mem = s.mem ∧ (chosen s n).regs.get 15 = order n ∧
      ∀ i : BitVec 5, i ≠ 10 → i ≠ 11 → i ≠ 15 → (chosen s n).regs.get i = s.regs.get i := by
  have testBit (x : PAddr) : (0 : PAddr).ult x = true ↔ x ≠ 0 := by
    rw [BitVec.ult_iff_toNat_lt,ne_eq,← BitVec.toNat_inj]
    change 0 < x.toNat ↔ x.toNat ≠ 0
    exact Nat.pos_iff_ne_zero
  unfold chosen order
  split
  · refine ⟨rfl,rfl,?_⟩
    intro i _ _ c
    simp only [State.set,RegMap.get,RegMap.set,ite_eq_right c]
  split
  · refine ⟨rfl,rfl,?_⟩
    intro i _ b c
    simp only [State.set,RegMap.get,RegMap.set,ite_eq_right b,ite_eq_right c]
  refine ⟨rfl,?_,?_⟩
  · simp only [least,testBit]
    split <;> rfl
  intro i a b c
  simp only [least,State.set,RegMap.get,RegMap.set,ite_eq_right a,ite_eq_right b,ite_eq_right c]

end M0.Runtime.Kspace.Table.DirectMap.Next
