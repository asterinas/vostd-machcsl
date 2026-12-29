import M0.Boot.RustCall
import MachCSL.WpMappedMemAmo

/-! The first console lock acquisition. In the initial ELF word 2, the
second byte is zero. The successful AMO sets it to one, and the old value
determines the branch out of the spin loop. -/

namespace M0.Rust

open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode
open M0.Bare M0.Mapped

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def debugRegs (r : RegMap) : RegMap :=
  ((r.set 17 0x4442434e).set 16 2).set 10 0x45

def callRegs (r : RegMap) : RegMap := debugRegs (beforeAmo r)

/-- Arguments to SBI debug console write-byte, together with the live
registers needed after the call. -/
theorem debug_argsAt {hid blob : Addr} (r : RegMap) (hdtb : r.get 11 = blob) (hart : r.get 10 = hid) :
    PreservedAt (callRegs r) hid blob ∧ (callRegs r).get 17 = 0x4442434e ∧
      (callRegs r).get 16 = 2 ∧ (callRegs r).get 10 = 0x45 := by
  exact ⟨⟨rfl, hdtb, hart, rfl, rfl⟩, rfl, rfl, rfl⟩

theorem debug_args (r : RegMap) (hdtb : r.get 11 = dtb) (hart : r.get 10 = 0) :
    Preserved (callRegs r) ∧ (callRegs r).get 17 = 0x4442434e ∧
      (callRegs r).get 16 = 2 ∧ (callRegs r).get 10 = 0x45 :=
  debug_argsAt r hdtb hart

variable [platform : Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

theorem lockPath (cpu : CPU) (c : MConf) (hc : Config (GF := GF) c)
    (r : RegMap) (ha : r.get 11 = serialVA) (hm : r.get 16 = 0x100)
    (hs : r.get 10 = 8) (F : IProp GF) :
    path cpu c (rv_pc% KA.riscv_boot [22]) iprop(gprFile cpu r ∗ F ∗ port 2)
      lockRows firstCall iprop(gprFile cpu (debugRegs r) ∗ F ∗ port 0x102) := by
  let r1 := r.set 17 2
  let r2 := r1.set 17 0
  let r3 := r2.set 17 0
  let r4 := r3.set 17 0x44424000
  let r5 := r4.set 17 0x4442434e
  let r6 := r5.set 16 2
  let r7 := r6.set 10 0x45
  have heq : r7 = debugRegs r := by
    simp only [debugRegs, r7, r6, r5, r4, r3, r2, r1, RegMap.set_set_same]
  have amo := execSpecF_amoor_w_aqMapped cpu c false KA.rootPPN hc.hok (T cpu) (token cpu)
    (rv_pc% KA.riscv_boot [22]) (rv_pc% KA.riscv_boot [23]) 17 11 16 (by decide) r serialPA 2#32
    (by rw [ha]; decide +kernel) (BootWindow.ram (by decide +kernel)) (by decide +kernel)
    (by rw [ha]; exact translate cpu hc _ _ _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  rw [hm, show BitVec.signExtend 64 2#32 = 2 by decide,
    show BitVec.setWidth 32 (0x100 : Addr) ||| 2#32 = 0x102 by decide] at amo
  rw [← heq]
  unfold lockRows firstCall
  refine step (pc' := (rv_pc% KA.riscv_boot [23])) (P' := iprop(gprFile cpu r1 ∗ F ∗ port 0x102))
    hc (amo.memAccess ?_) ?_
  · unfold port
    iintro ⟨HF, H⟩
    iframe H
    iintro H
    iframe H HF
  refine step (pc' := (rv_pc% KA.riscv_boot [24])) hc
    (regWrite (execSpecF_srlw_raw cpu _ c _ _ 17 17 10 (by decide) r1) 0
      (by rw [show r1.get 10 = 8 from hs, show r1.get 17 = 2 by rfl]; decide +kernel)) ?_
  refine step (pc' := (rv_pc% KA.riscv_boot [25])) hc
    (regWrite (execSpecF_andi cpu _ c _ _ 0xff 17 17 (by decide) r2) 0
      (by simp +decide [r2, RegMap.get])) ?_
  refine step (pc' := (rv_pc% KA.riscv_boot [31])) hc
    (((execSpecF_btype cpu _ c (rv_pc% KA.riscv_boot [25]) (rv_pc% KA.riscv_boot [26]) 0x18 17 0 (by decide)
      .BEQ r3 (by decide +kernel)).frame _).frameL _) ?_
  refine step (pc' := (rv_pc% KA.riscv_boot [32])) hc
    (regWrite (execSpecF_lui cpu _ c _ _ 0x44424 17 (by decide) r3) 0x44424000
      (by decide +kernel)) ?_
  refine step (pc' := (rv_pc% KA.riscv_boot [33])) hc
    (regWrite (execSpecF_addi cpu _ c _ _ 0x34e 17 17 (by decide) r4) 0x4442434e
      (by simp +decide [r4, RegMap.get])) ?_
  refine step (pc' := (rv_pc% KA.riscv_boot [34])) hc
    (regWrite (execSpecF_addi cpu _ c _ _ 2 16 0 (by decide) r5) 2
      (by simp +decide [RegMap.get])) ?_
  refine step (pc' := (rv_pc% KA.riscv_boot [35])) hc
    (regWrite (execSpecF_addi cpu _ c _ _ 0x45 10 0 (by decide) r6) 0x45
      (by simp +decide [RegMap.get])) ?_
  exact done cpu _ _ _

theorem entryPath (cpu : CPU) (c : MConf) (hc : Config (GF := GF) c)
    (r : RegMap) (hsp : r.get 2 = KA.sp) (ra dtb : Addr) :
    path (GF := GF) cpu c entry iprop(gprFile cpu r ∗ stack ra dtb ∗ port 2)
      entryRows firstCall iprop(gprFile cpu (callRegs r) ∗ stack (r.get 1) (r.get 11) ∗ port 0x102) :=
  (beforeAmoPath cpu c hc r hsp ra dtb).append (lockPath cpu c hc (beforeAmo r) rfl rfl rfl _)

end M0.Rust
