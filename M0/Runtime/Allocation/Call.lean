import M0.Code.Advance
import M0.Runtime.Allocation.ToMeta

/-! Link the 32-bit CPU count held by ostdInit to copy_bsp_for_ap's
argument. The two shifts erase any high bits of the original register. -/

namespace M0.Runtime.Allocation
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped

set_option maxHeartbeats 2200000
set_option maxRecDepth 16384

def invoke := rv_pc% KA.ostdInit [36]

def callRegs (r : RegMap) :=
  let x := r.get 8 <<< 32
  let s := (r.set 10 x).set 10 (x >>> 32)
  (s.set 1 (PcRel.upper (rv_next% invoke [2]) KA.copyBsp)).set 1 resume

variable {b : BootConfig} {r : RegMap} {m : Memory}

theorem call (bank : RamBank) (r : RegMap) (m : Memory) :
    program.step bank invoke ⟨r,m⟩ = some (KA.copyBsp,⟨callRegs r,m⟩) := by
  have eq : program.step bank invoke ⟨r,m⟩ =
      let x := withWord (r.get 8) (fun x => x <<< 32)
      let s := (r.set 10 x).set 10 (withWord x (fun y => y >>> 32))
      some (KA.copyBsp,⟨(s.set 1 (PcRel.upper (rv_next% invoke [2]) KA.copyBsp)).set 1 resume,m⟩) := by kernel_rfl
  simp only [withWord_eq] at eq
  exact eq

theorem invokeArgs {allowHigh : Bool} (p : Plan b allowHigh) (sp : r.get 2 = KernelInit.linked.second)
    (gp : bootGP r) (n : BitVec.extractLsb' 0 32 (r.get 8) = harts b) :
    Args b (callRegs r) := by
  refine ⟨rfl,sp,gp,n,?_⟩
  change (r.get 8 <<< 32 >>> 32).toNat = b.harts
  have low : (BitVec.extractLsb' 0 32 (r.get 8)).toNat = b.harts :=
    (congrArg BitVec.toNat n).trans (Nat.mod_eq_of_lt p.count)
  rw [BitVec.extractLsb'_toNat,Nat.shiftRight_zero] at low
  rw [BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
  omega

theorem fromCaller (p : Plan b) (bound : metaStart b ≤ linearLimit)
    (sp : r.get 2 = KernelInit.linked.second) (gp : bootGP r)
    (n : BitVec.extractLsb' 0 32 (r.get 8) = harts b) (h : Before b m) :
    ∃ t : State, program.run b.ram invoke ⟨r,m⟩ (blocks b + 1) = some (KA.frameMeta,t) ∧
      AtMeta b m t := by
  obtain ⟨t, run, out⟩ := toMeta p bound (invokeArgs p sp gp n) h
  exact ⟨t,first (call _ _ _) run,out⟩

end M0.Runtime.Allocation
