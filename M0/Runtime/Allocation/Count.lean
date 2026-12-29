import M0.Runtime.Allocation.Stack
import M0.Runtime.Init.Processors.Request

/-! The count supplied by the runtime bounds the checked multiply by
eight. In the one-hart case the first branch skips the table and loop. -/

namespace M0.Runtime.Allocation
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Blocks

set_option maxHeartbeats 2500000
set_option maxRecDepth 32768

def apCount (b : BootConfig) := BitVec.ofNat 64 (b.harts - 1)
def skipPC := M0.Processors.Request.skipPC
def requestPC (b : BootConfig) := if b.harts = 1 then skipPC else (rv_pc% KA.copyBsp [13])
def counted (b : BootConfig) (r : RegMap) := (r.set 2 callerSP).set 8 (apCount b)

variable {b : BootConfig} {m : Memory} {r : RegMap}

theorem Plan.count_eq {allowHigh : Bool} (p : Plan b allowHigh) : (apCount b).toNat = b.harts - 1 := by
  have := p.count
  exact Nat.mod_eq_of_lt (by omega)

theorem Plan.subtract {allowHigh : Bool} (p : Plan b allowHigh) (ha : (r.get 10).toNat = b.harts) :
    r.get 10 + 0xffffffffffffffff = apCount b := by
  have pos : 0 < b.harts := p.valid.hartsPos
  have := p.count
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, ha, p.count_eq]
  change (b.harts + 18446744073709551615) % 2^64 = _
  omega

private theorem checkZero (r : RegMap) (m : Memory) (bank : RamBank) :
    Act.run (rv_pc% KA.copyBsp [12]) (rv_pc% KA.copyBsp [13]) ⟨r,m⟩
      (.core (.simple (.branch .BEQ 8 0 M0.Processors.Request.zeroOffset))) bank =
      some ((if r.get 8 == 0 then skipPC else (rv_pc% KA.copyBsp [13])), ⟨r,m⟩) := by
  simp only [Act.run, Action.compute, computeSimple]
  rw [ite_eq_left (by decide +kernel), withWord_eq, withWord_eq]
  rfl

theorem count {allowHigh : Bool} (p : Plan b allowHigh) (sp : r.get 2 = KernelInit.linked.second)
    (ha : (r.get 10).toNat = b.harts) (stack : Stack m) :
    ∃ t, program.step b.ram KA.copyBsp ⟨r,m⟩ =
      some (requestPC b,⟨counted b r,t⟩) ∧ Writes m t framePA 80 ∧ Stack.Restores r t := by
  obtain ⟨t, push, w, slots⟩ := Stack.push p sp stack
  have eq : suffixRun copyBsp_at0 11 b.ram ((rv_pc% KA.copyBsp [11]), ⟨r.set 2 callerSP,t⟩) =
      (Act.run (rv_pc% KA.copyBsp [12]) (rv_pc% KA.copyBsp [13])
        ⟨(r.set 2 callerSP).set 8 (applyWord (· + ·) (r.get 10) 0xffffffffffffffff),t⟩
        (.core (.simple (.branch .BEQ 8 0 M0.Processors.Request.zeroOffset))) b.ram).bind (suffixRun copyBsp_at0 13 b.ram) := by
    kernel_rfl
  have test : ((counted b r).get 8 == 0) = decide (b.harts = 1) := by
    change (apCount b == 0) = _
    have pos : 0 < b.harts := p.valid.hartsPos
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj, p.count_eq]
    change b.harts - 1 = 0 ↔ _
    omega
  refine ⟨t,?_,w,slots⟩
  rw [push,eq,applyWord_eq,p.subtract ha,checkZero,Option.bind_some]
  unfold counted at test
  simp only [test, decide_eq_true_eq]
  rfl

def sizeLimit (r : RegMap) :=
  (((r.set 10 0).set 10 1).set 10 0x2000000000000000).set 10 0x1ffffffffffffe01

theorem high {allowHigh : Bool} (p : Plan b allowHigh) (n : r.get 8 = apCount b) (m : Memory) :
    program.step b.ram (rv_pc% KA.copyBsp [13]) ⟨r,m⟩ =
      some ((rv_pc% KA.copyBsp [15]),⟨r.set 10 0,m⟩) := by
  have eq : program.step b.ram (rv_pc% KA.copyBsp [13]) ⟨r,m⟩ =
      (Act.run (rv_pc% KA.copyBsp [14]) (rv_pc% KA.copyBsp [15])
        ⟨r.set 10 (withWord (r.get 8) (fun x => x >>> 61)),m⟩
        (.core (.simple (.branch .BNE 10 0 M0.Processors.Request.overflowOffset))) b.ram).bind (suffixRun copyBsp_at13 2 b.ram) := by
    kernel_rfl
  have zero : apCount b >>> 61 = 0 := by
    have := p.count
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,p.count_eq]
    exact Nat.div_eq_of_lt (by omega)
  rw [eq,withWord_eq,n,zero]
  rfl

theorem limitCount {allowHigh : Bool} (p : Plan b allowHigh) (n : r.get 8 = apCount b) (m : Memory) :
    program.step b.ram (rv_pc% KA.copyBsp [15]) ⟨r.set 10 0,m⟩ =
      some ((rv_pc% KA.copyBsp [19]),⟨sizeLimit r,m⟩) := by
  have eq : program.step b.ram (rv_pc% KA.copyBsp [15]) ⟨r.set 10 0,m⟩ =
      (Act.run (rv_pc% KA.copyBsp [18]) (rv_pc% KA.copyBsp [19]) ⟨sizeLimit r,m⟩
        (.core (.simple (.branch .BGEU 8 10 M0.Processors.Request.largeOffset))) b.ram).bind (suffixRun copyBsp_at15 4 b.ram) := by
    kernel_rfl
  have ok : MachCSL.bcond .BGEU ((sizeLimit r).get 8) ((sizeLimit r).get 10) = false := by
    change (!(r.get 8).ult 0x1ffffffffffffe01) = false
    rw [n,Bool.not_eq_false', BitVec.ult_iff_toNat_lt,p.count_eq]
    have := p.count
    change b.harts-1 < 2^61-511
    omega
  rw [eq, branch (pc := (rv_pc% KA.copyBsp [18])) (k := M0.Processors.Request.largeOffset) ok]
  rfl

end M0.Runtime.Allocation
