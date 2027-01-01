import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Regions.Measure

/-! At row j, a1 is the byte count for the exact suffix starting
at j. The back edge executes precisely when another row exists. -/
namespace M0.Runtime.Kspace.Table.Boot.DescriptorMap.Regions
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open M0.Regions.Normalize
open PadIntegral (Read)
open Report (Word)
open Iris

set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

variable {b : BootConfig} {s t u v z : State} {a lo hi : PAddr}
    {n i j : Nat} {rs : List Region} {m : Memory}

open PadIntegral (branch load)

structure Active (s t : State) (n j : Nat) : Prop where
  mem : t.mem = s.mem
  keeps : ∀ k : BitVec 5, k ∉ [10,11,12,13] → t.regs.get k = s.regs.get k
  cursor : t.regs.get 10 = ptr j
  left : t.regs.get 11 = bound (n-j)
  kernel : t.regs.get 12 = 4

def loaded (s : State) (tag : BitVec 8) := s.set 13 (tag.zeroExtend 64)

def advanced (s : State) (n j : Nat) (tag : BitVec 8) :=
  ((loaded s tag).set 11 (bound (n-(j+1)))).set 10 (ptr (j+1))

theorem inspectRun (h : Active s t n j) {x : BitVec 8}
    (tag : Read imageBank s.mem (ptr j) 1 x) :
    Early.run loopPC t inspect imageBank =
      some ((if decide (x = 4) then foundPC else nextPC),loaded t x) := by
  have test : bcond .BEQ (x.zeroExtend 64) (t.regs.get 12) = decide (x = 4) := by
    rw [h.kernel,bcond,Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]
    constructor
    · intro eq
      have e := congrArg (BitVec.setWidth 8) eq
      simpa [BitVec.zeroExtend] using e
    intro eq
    rw [eq]
    rfl
  rw [← h.mem] at tag
  apply Instruction.link (ops := rv_ops% inspect) (by kernel_rfl)
  erw [load (op := .lbu) (x := x) tag (by exact (BitVec.add_zero _).trans h.cursor),
    branch (dest := foundPC) (decide (x = 4)) (by decide +kernel)
      (by exact test) (by kernel_rfl)]
  rfl

theorem stepRun (h : Active s t n j) (fits : n ≤ capacity) (inRange : j < n) (x : BitVec 8) :
    Early.run nextPC (loaded t x) step imageBank =
      some ((if decide (j+1 < n) then loopPC else absentPC),advanced t n j x) := by
  have nextPtr : t.regs.get 10 + 24 = ptr (j+1) := by
    rw [h.cursor,ptr,ptr,Mark.Select.step,BitVec.add_assoc,BitVec.add_assoc]
    rfl
  have dec : t.regs.get 11 + (-24) = bound (n-(j+1)) := by
    rw [h.left,bound,bound,show n-j = (n-(j+1))+1 by omega,Nat.mul_succ,BitVec.ofNat_add,
      BitVec.add_assoc,show BitVec.ofNat 64 24 + (-24) = 0#64 by decide,BitVec.add_zero]
  have more : bcond .BNE (bound (n-(j+1))) 0 = decide (j+1 < n) := by
    change n ≤ 512 at fits
    rw [bcond,Bool.eq_iff_iff,bne_iff_ne,decide_eq_true_eq,Ne,← BitVec.toNat_inj,
      bound,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    change ¬24*(n-(j+1)) = 0 ↔ _
    omega
  apply Instruction.link (ops := rv_ops% step) (by kernel_rfl)
  erw [Steps.addi (bound (n-(j+1))) (by exact dec),Steps.addi (ptr (j+1)) (by exact nextPtr),
    branch (dest := loopPC) (decide (j+1 < n)) (by decide +kernel)
      (by exact more) (by kernel_rfl)]
  rfl

theorem Active.advance (h : Active s t n j) (x : BitVec 8) :
    Active s (advanced t n j x) n (j+1) := by
  refine ⟨h.mem,?_,rfl,rfl,h.kernel⟩
  intro k other
  rw [← h.keeps k other]
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at other
  simp only [advanced,loaded,State.set,RegMap.get,RegMap.set,ite_eq_right other.1,
    ite_eq_right other.2.1,ite_eq_right other.2.2.2]

theorem loop {t : State} {j : Nat} (ready : Ready s.mem n i) (h : Active s t n j) (within : j ≤ i) (lt : j < n) :
    ∃ u, Route (inspect ++ step) loopPC t (target n i) u ∧ Post s u n i := by
  by_cases hit : j = i
  · subst j
    have go := inspectRun h (ready.hit lt)
    rw [ite_eq_left (by decide)] at go
    rw [target,ite_eq_left lt]
    refine ⟨_,(Route.exactRun go).left _,h.mem,?_,fun _ => h.cursor⟩
    intro k other
    rw [← h.keeps k other]
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at other
    simp only [loaded,State.set,RegMap.get,RegMap.set,ite_eq_right other.2.2.2]
  obtain ⟨x,tag,different⟩ := ready.before j (by omega)
  have go := inspectRun h tag
  rw [ite_eq_right (by rw [decide_eq_true_eq]; exact different)] at go
  have advance := stepRun h ready.fits lt x
  have nextState := h.advance x
  by_cases more : j+1 < n
  · rw [ite_eq_left (by simp [more])] at advance
    obtain ⟨u,path,out⟩ := loop (t := advanced t n j x) (j := j+1) ready nextState (by omega) more
    exact ⟨u,(Route.exactRun (Early.run_chain go advance)).thenRun path,out⟩
  rw [ite_eq_right (by simp [more])] at advance
  have absent : ¬i < n := by omega
  rw [target,ite_eq_right absent]
  exact ⟨_,Route.exactRun (Early.run_chain go advance),nextState.mem,nextState.keeps,
    fun impossible => False.elim (absent impossible)⟩
termination_by n-j

end M0.Runtime.Kspace.Table.Boot.DescriptorMap.Regions
