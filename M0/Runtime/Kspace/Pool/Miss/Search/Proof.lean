import M0.Code.Project
import M0.Runtime.Kspace.Pool.Miss.Search.Spec
import M0.Runtime.Metadata.Steps

/-! The first LD uses base + 96 + 16. The loop reads one count per
iteration, increments the address by 32, and stops when the signed
byte displacement to the end reaches zero. -/
namespace M0.Runtime.Kspace.Pool.Miss.Search
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Metadata
open M0.Runtime.Metadata.Borrow
open PadIntegral (Read core load branch)

set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

private def setupOps : List Instruction := rv_ops% beginSearch
private def probeOps : List Instruction := rv_ops% probe

private def delta (i : Nat) := BitVec.ofNat 64 (32 * i) - 576
private def previous (i : Nat) := BitVec.ofNat 64 (i-1)

private structure Cursor (s t : State) (i : Nat) : Prop extends Post s t where
  left : t.regs.get 11 = delta i
  ptr : t.regs.get 12 = countVA i
  order : t.regs.get 14 = previous i

private def prepared (r : RegMap) :=
  let q := ((r.set 11 17).set 13 96).set 12 (KA.localPool + 8 + 96)
  let q := ((q.set 11 0).set 18 3).set 11 544
  ((q.set 11 (delta 4)).set 12 (countVA 4)).set 14 (previous 4)

private def advanced (r : RegMap) (i : Nat) :=
  let q := (r.set 13 0).set 11 (delta (i+1))
  (q.set 12 (countVA (i+1))).set 14 (previous (i+1))

variable {s u : State} {i : Nat}

private theorem setup (h : Ready s) :
    ∃ t, Early.run entry s beginSearch imageBank = some (loopPC,t) ∧ Cursor s t 4 := by
  have first : Read imageBank s.mem (countVA 3) 8 0 :=
    ⟨by decide +kernel,h.empty 3 (by decide) (by decide)⟩
  let r := (s.regs.set 9 3).set 10 (KA.localPool + 8)
  have step : Early.run entry ⟨r,s.mem⟩ beginSearch imageBank =
      some (loopPC,⟨prepared r,s.mem⟩) := by
    apply Instruction.link (ops := setupOps) (by kernel_rfl)
    dsimp only [r,setupOps]
    erw [core 11 17,
      branch (dest := exitPC) false (by decide +kernel) (by kernel_rfl) (by kernel_rfl),
      core 13 96,core 12 (KA.localPool + 8 + 96),load (op := .ld) first (by kernel_rfl),
      core 18 3,
      branch (dest := rv_pc% KA.localAllocChunk [21]) false
        (by decide +kernel) (by kernel_rfl) (by kernel_rfl),
      core 11 544,
      branch (dest := exitPC) false (by decide +kernel) (by kernel_rfl) (by kernel_rfl),
      core 11 (delta 4),core 12 (countVA 4),core 14 (previous 4)]
    kernel_rfl
  dsimp only [r] at step
  rw [set_known _ _ _ h.order,set_known _ _ _ h.pool] at step
  refine ⟨_,step,⟨rfl,rfl,rfl,rfl,rfl,?_⟩,rfl,rfl,rfl⟩
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
  obtain ⟨a,b,c,d,e⟩ := hk
  simp only [prepared,RegMap.get,RegMap.set,ite_eq_right a,ite_eq_right b,ite_eq_right c,
    ite_eq_right d,ite_eq_right e]

/-- Check only address arithmetic and the branch condition on the finite
set of orders. All data loads below still use the caller's memory. -/
private theorem arithmetic : ∀ j : Fin 18, 4 ≤ j.val →
    legal (countVA j.val) 8 imageBank = true ∧
    delta j.val + 32 = delta (j.val+1) ∧
    countVA j.val + 32 = countVA (j.val+1) ∧
    previous j.val + 1 = previous (j.val+1) ∧
    (delta (j.val+1) != 0) = decide (j.val+1 < 18) := by decide +kernel

private theorem advance (h : Ready s) (cur : Cursor s u i) (lo : 4 ≤ i) (hi : i < 18) :
    ∃ t, Early.run loopPC u probe imageBank =
      some ((if i+1 < 18 then loopPC else exitPC),t) ∧ Cursor s t (i+1) := by
  obtain ⟨leg,off,ptr,prev,test⟩ := arithmetic ⟨i,hi⟩ lo
  have word : Read imageBank u.mem (countVA i) 8 0 :=
    ⟨leg,by rw [cur.mem]; exact h.empty i (by omega) hi⟩
  have left : u.regs.get 11 + 32 = delta (i+1) := cur.left ▸ off
  have nextPtr : u.regs.get 12 + 32 = countVA (i+1) := cur.ptr ▸ ptr
  have order : u.regs.get 14 + 1 = previous (i+1) := cur.order ▸ prev
  have step : Early.run loopPC u probe imageBank =
      some ((if i+1 < 18 then loopPC else exitPC),⟨advanced u.regs i,u.mem⟩) := by
    apply Instruction.link (ops := probeOps) (by kernel_rfl)
    dsimp only [probeOps]
    erw [Segment.deref word cur.ptr,
      branch (dest := rv_pc% KA.localAllocChunk [176]) false
        (by decide +kernel) (by kernel_rfl) (by kernel_rfl),
      Steps.addi (delta (i+1)) (by exact left),Steps.addi (countVA (i+1)) (by exact nextPtr),
      Steps.addi (previous (i+1)) (by exact order),
      branch (dest := loopPC) (decide (i+1 < 18)) (by decide +kernel) (by exact test) (by kernel_rfl)]
    simp only [decide_eq_true_eq]
    rfl
  refine ⟨_,step,⟨cur.mem,cur.ra,cur.sp,cur.gp,cur.s3,?_⟩,rfl,rfl,rfl⟩
  intro k hk
  refine Eq.trans ?_ (cur.keeps k hk)
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
  obtain ⟨a,b,c,d,_⟩ := hk
  simp only [advanced,RegMap.get,RegMap.set,ite_eq_right a,ite_eq_right b,ite_eq_right c,
    ite_eq_right d]

private theorem scan (h : Ready s) {u : State} {i : Nat} (cur : Cursor s u i)
    (lo : 4 ≤ i) (hi : i < 18) :
    ∃ t, Route probe loopPC u exitPC t ∧ Post s t := by
  obtain ⟨v,step,after⟩ := advance h cur lo hi
  by_cases more : i+1 < 18
  · rw [ite_eq_left more] at step
    obtain ⟨t,rest,done⟩ := scan h after (by omega) more
    exact ⟨t,(Route.exactRun step).thenRun rest,done⟩
  rw [ite_eq_right more] at step
  exact ⟨v,.exactRun step,after.toPost⟩
termination_by 18 - i

theorem run (h : Ready s) : ∃ t, Route sites entry s exitPC t ∧ Post s t := by
  obtain ⟨u,first,cur⟩ := setup h
  obtain ⟨t,rest,done⟩ := scan h cur (by decide) (by decide)
  exact ⟨t,(Route.exactRun first).append rest,done⟩

end M0.Runtime.Kspace.Pool.Miss.Search
