import M0.Code.Advance
import M0.Runtime.Metadata.Borrow.Finish.Spec
import M0.Runtime.PadIntegral.Steps

/-! The load sequence uses the same register/offset list as the stores
in the prologue. A restored register never changes the load base. -/
namespace M0.Runtime.Metadata.Borrow.Finish
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare
open Allocation (imageBank)
open M0.Early.Instruction (execute)
open Skip (exitPC)

set_option maxRecDepth 32768
set_option maxHeartbeats 1600000

/-- Decode checks fix the width of each run of stack loads. This
covers both C.LDSP (2) and LD (4) without changing their effects. -/
def loadsAt (width : Nat) (pc : PAddr) : Saves → List Instruction
  | [] => []
  | c :: cs => ⟨pc,pc+BitVec.ofNat 64 width,.load .ld c.1 2 c.2⟩ ::
      loadsAt width (pc+BitVec.ofNat 64 width) cs

abbrev loads := loadsAt 2

def ops : List Instruction :=
  loads exitPC Walk.callee ++
    [⟨(rv_next% exitPC [9]),(rv_next% exitPC [10]),.core (.simple (.addi 2 2 96))⟩,
     ⟨(rv_next% exitPC [10]),(rv_next% exitPC [11]),.core (.jalr 0 1 0)⟩]

theorem linked : sites.map Site.instruction = ops := by kernel_rfl

variable {r q : RegMap} {s : State} {m : Memory}

theorem popAt (width : Nat) {pc : PAddr} {tail : List Instruction} {xs : Saves}
    (valid : ∀ c ∈ xs, c.1 ≠ 0 ∧ c.1 ≠ 2)
    (saved : ∀ c ∈ xs, PadIntegral.Read imageBank m
      (q.get 2 + c.2.signExtend 64) 8 (r.get c.1)) :
    execute imageBank pc ⟨q,m⟩ (loadsAt width pc xs ++ tail) =
      execute imageBank (pc + BitVec.ofNat 64 (xs.length * width))
        ⟨restored r q xs,m⟩ tail := by
  induction xs generalizing pc q with
  | nil => simp [loadsAt,restored]
  | cons c xs ih =>
    obtain ⟨⟨nz,ns⟩,regs⟩ := List.forall_mem_cons.mp valid
    obtain ⟨h,rest⟩ := List.forall_mem_cons.mp saved
    rw [loadsAt,List.cons_append,PadIntegral.load (op := .ld) h rfl nz]
    have keep : (q.set c.1 (r.get c.1)).get 2 = q.get 2 := by
      simp only [RegMap.get,RegMap.set,ite_eq_right (Ne.symm ns)]
    have step := ih (pc := pc+BitVec.ofNat 64 width) (q := q.set c.1 (r.get c.1))
      regs (by rw [keep]; exact rest)
    refine step.trans ?_
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm _ width,BitVec.ofNat_add,BitVec.add_assoc]
    rfl

private theorem pop {pc : PAddr} {tail : List Instruction} {xs : Saves}
    (valid : ∀ c ∈ xs, c.1 ≠ 0 ∧ c.1 ≠ 2)
    (saved : ∀ c ∈ xs, PadIntegral.Read imageBank m
      (q.get 2 + c.2.signExtend 64) 8 (r.get c.1)) :
    execute imageBank pc ⟨q,m⟩ (loads pc xs ++ tail) =
      execute imageBank (pc + BitVec.ofNat 64 (xs.length * 2))
        ⟨restored r q xs,m⟩ tail :=
  popAt 2 valid saved

private theorem executeAll (h : Ready r ⟨q,m⟩) :
    execute imageBank exitPC ⟨q,m⟩ ops =
      some (jumpPc (r.get 1),⟨result r q,m⟩) := by
  have sp : q.get 2 = r.get 2 + (-96) := h.sp
  have base : (restored r q Walk.callee).get 2 + BitVec.signExtend 64 (96#12) = r.get 2 := by
    change q.get 2 + 96 = _
    rw [sp,BitVec.add_assoc]
    exact BitVec.add_zero _
  unfold ops
  erw [pop (r := r) (by decide +kernel) h.saved,PadIntegral.adjust (r.get 2) base,
    PadIntegral.jump (dest := jumpPc (r.get 1)) (by rfl)]
  rfl

theorem run (h : Ready r s) :
    ∃ t, Early.run exitPC s sites imageBank = some (jumpPc (r.get 1),t) ∧ Post r s t := by
  refine ⟨_,Instruction.link linked (executeAll (q := s.regs) (m := s.mem) h),rfl,rfl,?_,rfl⟩
  intro item hi
  simp only [Walk.callee,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

end M0.Runtime.Metadata.Borrow.Finish
