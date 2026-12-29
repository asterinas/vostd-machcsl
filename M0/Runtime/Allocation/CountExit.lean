import M0.Code.Advance
import M0.Runtime.Allocation.CountEntry

/-! Return the 32-bit wrapping counter as Some whenever its low bits
match the positive configured cardinality. No high-bit invariant is
needed at return or at the AP request. -/

namespace M0.Runtime.Allocation.Processors
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Blocks M0.Runtime.Report

set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

def someRegs (r : RegMap) := (r.set 10 1).set 11 (r.get 8)
def returned (old r : RegMap) :=
  (Stack.restore (pushed old) (someRegs r) saved).set 2 KernelInit.linked.second
def received (old r : RegMap) := ((returned old r).set 10 1).set 8 (r.get 8)

variable {b : BootConfig} {r old : RegMap} {m : Memory}

theorem positive {allowHigh : Bool} (p : Plan b allowHigh) (n : BitVec.extractLsb' 0 32 (r.get 8) = harts b) :
    (0#64).ult (r.get 8) = true := by
  rw [BitVec.ult_iff_toNat_lt]
  have low : (BitVec.extractLsb' 0 32 (r.get 8)).toNat = b.harts :=
    (congrArg BitVec.toNat n).trans (Nat.mod_eq_of_lt p.count)
  rw [BitVec.extractLsb'_toNat,Nat.shiftRight_zero] at low
  have := p.valid.hartsPos
  change 0 < (r.get 8).toNat
  omega

theorem exit {allowHigh : Bool} (p : Plan b allowHigh) (hs : r.get 2 = sp) (slots : Restores (pushed old) m)
    (n : BitVec.extractLsb' 0 32 (r.get 8) = harts b) :
    program.step b.ram finish ⟨r,m⟩ = some (link,⟨returned old r,m⟩) := by
  have eq : program.step b.ram finish ⟨r,m⟩ =
      let v := if (0#64).ult (r.get 8) then (1 : PAddr) else 0
      let q := (r.set 10 v).set 11 (applyWord (· + ·) 0#64 (r.get 8))
      loads b.ram (suffixRun processorCount_at168 15 b.ram) ((rv_next% finish [2])) saved ((rv_next% finish [2]), ⟨q,m⟩) := by kernel_rfl
  simp only [positive p n,ite_true,applyWord_eq,BitVec.zero_add] at eq
  have endStep : suffixRun processorCount_at168 15 b.ram ((rv_next% finish [15]),
      ⟨Stack.restore (pushed old) (someRegs (r.set 2 sp)) saved,m⟩) =
      some (link,⟨returned old (r.set 2 sp),m⟩) := by kernel_rfl
  rw [set_known _ _ _ hs] at endStep
  exact eq.trans ((pop p (r := someRegs r) hs _ _ _ validSaved slots).trans endStep)

theorem receive (bank : RamBank) (old r : RegMap) (m : Memory) :
    program.step bank link ⟨returned old r,m⟩ = some (invoke,⟨received old r,m⟩) := by
  have eq : program.step bank link ⟨returned old r,m⟩ = some (invoke,
      ⟨((returned old r).set 10 1).set 8 (applyWord (· + ·) 0#64 (r.get 8)),m⟩) := by kernel_rfl
  rw [applyWord_eq,BitVec.zero_add] at eq
  exact eq

theorem endCount {allowHigh : Bool} (p : Plan b allowHigh) (hs : r.get 2 = sp) (slots : Restores (pushed old) m)
    (n : BitVec.extractLsb' 0 32 (r.get 8) = harts b) :
    program.run b.ram finish ⟨r,m⟩ 2 = some (invoke,⟨received old r,m⟩) :=
  first (exit p hs slots n) (first (k := 0) (receive _ _ _ _) rfl)

theorem throughMeta (p : Plan b) (bound : metaStart b ≤ linearLimit)
    (hs : r.get 2 = sp) (gp : bootGP r) (slots : Restores (pushed old) m)
    (n : BitVec.extractLsb' 0 32 (r.get 8) = harts b) (h : Before b m) :
    ∃ out : State, program.run b.ram finish ⟨r,m⟩ (2 + (blocks b + 1)) =
      some (KA.frameMeta,out) ∧ AtMeta b m out := by
  obtain ⟨out, run, post⟩ := fromCaller p bound (r := received old r) rfl gp n h
  exact ⟨out,transfer (endCount p hs slots n) run,post⟩

end M0.Runtime.Allocation.Processors
