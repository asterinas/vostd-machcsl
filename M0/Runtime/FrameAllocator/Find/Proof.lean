import M0.Runtime.FrameAllocator.Find.Spec
import M0.Runtime.Metadata.Steps

/-! Every iteration whose cursor is strictly below the end performs
one checked byte load. Non-usable tags continue the search. -/
namespace M0.Runtime.FrameAllocator.Find
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation
open Metadata Metadata.Borrow M0.Regions.Normalize
open PadIntegral (branch load move)
open Mark (cursor)

set_option maxRecDepth 65536
set_option maxHeartbeats 1300000

def checkOps := rv_ops% check
def readOps := rv_ops% read

variable {rs : List Region} {s : State} {j : Nat}

theorem cursor_ne {i n : Nat} (lt : i < n) (le : n ≤ capacity) : cursor i ≠ cursor n := by
  change n ≤ 512 at le
  intro eq
  have eq' := congrArg (fun x => (x - (KA.earlyInfo+0x38)).toNat) eq
  simp only [Mark.cursor,BitVec.add_comm (KA.earlyInfo+0x38),BitVec.add_sub_cancel,
    BitVec.toNat_ofNat] at eq'
  have smaller := Nat.mul_lt_mul_of_pos_left lt (show 0 < 24 by decide)
  have range : 24 * n < 2^64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ le) (by decide)
  rw [Nat.mod_eq_of_lt (Nat.lt_trans smaller range),Nat.mod_eq_of_lt range] at eq'
  exact Nat.ne_of_lt smaller eq'

private theorem done (h : Ready rs j s) (endp : ¬ j < rs.length) :
    Route sites entry s stop s := by
  have cond : bcond .BEQ (s.regs.get 10) (s.regs.get 9) = true := by
    rw [h.ptr,h.regs.limit,Nat.le_antisymm h.bound (by omega)]
    simp [bcond]
  apply Route.left _ read
  apply Route.exactRun
  apply Instruction.link (ops := checkOps) (by kernel_rfl)
  unfold checkOps
  erw [branch (dest := stop) true (by decide +kernel) cond (by kernel_rfl)]
  rfl

def advanced (s : State) (j : Nat) (x : Region) : State :=
  let r := (s.regs.set 12 (x.tag.zeroExtend 64)).set 25 (cursor (j+1))
  ⟨r.set 10 (cursor (j+1)),s.mem⟩

theorem preserved {n : Nat} (regs : Registers s.regs n) (x : Region) :
    Registers (advanced s j x).regs n :=
  ⟨regs.sp,regs.limit,regs.high,regs.third,regs.second,regs.first,regs.usable,regs.two,
    regs.empty,regs.traceLevel⟩

private theorem advance (h : Ready rs j s) (lt : j < rs.length) :
    Route sites entry s (if rs[j].tag = 8 then hit else entry) (advanced s j rs[j]) := by
  have record := Mark.Select.record (Nat.lt_of_lt_of_le lt h.table.fits)
    (h.table.entries.2 ⟨j,lt⟩)
  have cond : bcond .BEQ (s.regs.get 10) (s.regs.get 9) = false := by
    rw [h.ptr,h.regs.limit]
    exact beq_eq_false_iff_ne.mpr (cursor_ne lt h.table.fits)
  have tag : bcond .BNE (rs[j].tag.zeroExtend 64) (s.regs.get 29) = !(rs[j].tag == 8) := by
    rw [h.regs.usable]
    have eq : rs[j].tag.zeroExtend 64 = 8 ↔ rs[j].tag = 8 := by
      constructor
      · intro eq
        have e := congrArg (BitVec.setWidth 8) eq
        simpa [BitVec.zeroExtend] using e
      intro eq
      rw [eq]
      rfl
    change (!(rs[j].tag.zeroExtend 64 == 8)) = _
    apply congrArg Bool.not
    rw [Bool.eq_iff_iff,beq_iff_eq,beq_iff_eq]
    exact eq
  apply Route.exactRun
  apply Instruction.link (ops := checkOps ++ readOps) (by kernel_rfl)
  simp only [checkOps,readOps,List.cons_append,List.nil_append]
  erw [branch (dest := stop) false (by decide +kernel) cond (by kernel_rfl),
    load (op := .lbu) (x := rs[j].tag) record.tag (by exact congrArg (·+16) h.ptr),
    Steps.addi (cursor (j+1)) (by exact (congrArg (·+24) h.ptr).trans (Mark.Select.step j).symm),
    move (cursor (j+1)),branch (dest := entry) _ (by decide +kernel)
      (by exact tag) (by kernel_rfl)]
  by_cases usable : rs[j].tag = 8
  · rw [ite_eq_left usable,beq_iff_eq.mpr usable]
    rfl
  rw [ite_eq_right usable,beq_eq_false_iff_ne.mpr usable]
  rfl

theorem run {s : State} {j : Nat} (h : Ready rs j s) :
    ∃ t, Route sites entry s (dest (findFrom rs j)) t ∧ Post rs j s t := by
  by_cases lt : j < rs.length
  · have step := advance h lt
    have regs := preserved (j := j) h.regs rs[j]
    rw [findFrom,dite_eq_left lt]
    by_cases ok : rs[j].tag = 8
    · rw [ite_eq_left ok] at step ⊢
      refine ⟨_,step,regs,rfl,rfl,?_⟩
      intro i eq
      rw [findFrom,dite_eq_left lt,ite_eq_left ok] at eq
      cases Option.some.inj eq
      rfl
    rw [ite_eq_right ok] at step ⊢
    obtain ⟨t,rest,out⟩ := run (j := j+1) (s := advanced s j rs[j])
      ⟨regs,rfl,h.table,lt⟩
    refine ⟨t,step.thenRun rest,out.regs,out.gp,out.mem,?_⟩
    intro i eq
    rw [findFrom,dite_eq_left lt,ite_eq_right ok] at eq
    exact out.found i eq
  rw [findFrom,dite_eq_right lt]
  refine ⟨_,done h lt,h.regs,rfl,rfl,?_⟩
  intro i eq
  rw [findFrom,dite_eq_right lt] at eq
  contradiction
termination_by rs.length-j

end M0.Runtime.FrameAllocator.Find
