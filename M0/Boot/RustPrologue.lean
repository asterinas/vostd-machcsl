import M0.Boot.RustExec
import M0.Boot.Paging.Mapped

/-! The Rust stack frame and initial serial-port check. All data accesses
reuse the boot mapping. In particular these stores do not rely on a
pre-established kernel ABI frame or a read-only code identity map. -/

namespace M0.Rust

open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode
open M0.Bare M0.Mapped

set_option maxHeartbeats 4000000
set_option maxRecDepth 65536

def prologueRegs (r : RegMap) : RegMap :=
  ((((r.set 2 stackVA).set 12 (r.get 11)).set 13 (r.get 10)).set 10 (PcRel.upper (rv_pc% KA.riscv_boot [4]) serialVA)).set 14 serialVA

def serialRegs (r : RegMap) : RegMap := ((r.set 10 2).set 11 2).set 15 0

variable [platform : Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

/-- Two slots touched before the first call. The rest of the 128-byte stack
frame remains with the caller. -/
def stack (ra dtb : Addr) : IProp GF := iprop%
  bytesPointsTo (KA.stackTop - 0x8) 8 (DFrac.own 1) ra ∗
  bytesPointsTo (KA.stackTop - 0x80) 8 (DFrac.own 1) dtb

/-- A word contains both the port state and the lock byte. -/
def port (w : BitVec 32) : IProp GF := bytesPointsTo serialPA 4 (DFrac.own 1) w

theorem prologuePath (cpu : CPU) (c : MConf) (hc : Config (GF := GF) c)
    (r : RegMap) (hsp : r.get 2 = KA.sp) (ra dtb : Addr) (F : IProp GF) :
    path cpu c entry iprop(gprFile cpu r ∗ stack ra dtb ∗ F) prologueRows (rv_pc% KA.riscv_boot [7])
      iprop(gprFile cpu (prologueRegs r) ∗ stack (r.get 1) (r.get 11) ∗ F) := by
  let r1 := r.set 2 stackVA
  let r2 := r1.set 12 (r.get 11)
  let r3 := r2.set 13 (r.get 10)
  let r4 := r3.set 10 (PcRel.upper (rv_pc% KA.riscv_boot [4]) serialVA)
  have s1 : r1.get 2 + BitVec.signExtend 64 120#12 = (KA.sp - 0x8) := by
    simp +decide [r1, stackVA, RegMap.get]
  have s2 : r4.get 2 + BitVec.signExtend 64 0#12 = stackVA := by
    simp +decide [r4, r3, r2, r1, RegMap.get, RegMap.set]
  have store1 := execSpecF_sdMapped cpu c false KA.rootPPN hc.hok (T cpu) (token cpu)
    (rv_pc% KA.riscv_boot [1]) (rv_pc% KA.riscv_boot [2]) 120#12 2 1 r1 (KA.stackTop - 0x8) ra
    (by rw [s1]; decide +kernel) (BootWindow.ram (by decide +kernel)) (by decide +kernel)
    (by rw [s1]; exact translate cpu hc _ _ _ (Or.inr (Or.inr (Or.inl rfl))))
  have store2 := execSpecF_sdMapped cpu c false KA.rootPPN hc.hok (T cpu) (token cpu)
    (rv_pc% KA.riscv_boot [5]) (rv_pc% KA.riscv_boot [6]) 0#12 2 11 r4 (KA.stackTop - 0x80) dtb
    (by rw [s2]; decide +kernel) (BootWindow.ram (by decide +kernel)) (by decide +kernel)
    (by rw [s2]; exact translate cpu hc _ _ _ (Or.inr (Or.inr (Or.inl rfl))))
  rw [show r1.get 1 = r.get 1 by rfl] at store1
  rw [show r4.get 11 = r.get 11 by rfl] at store2
  unfold entry prologueRows
  refine step (pc' := (rv_pc% KA.riscv_boot [1])) hc
    (regWrite (execSpecF_addi cpu _ c _ _ 0xf80 2 2 (by decide) r) stackVA
      (by rw [hsp]; decide +kernel)) ?_
  refine step (pc' := (rv_pc% KA.riscv_boot [2]))
    (P' := iprop(gprFile cpu r1 ∗ stack (r.get 1) dtb ∗ F)) hc (store1.memAccess ?_) ?_
  · unfold stack
    iintro ⟨⟨Hra, Hdtb⟩, HF⟩
    iframe Hra
    iintro Hra
    iframe Hra Hdtb HF
  refine step (pc' := (rv_pc% KA.riscv_boot [3])) hc
    (regWrite (execSpecF_add cpu _ c _ _ 12 0#5 11 (by decide) r1) (r.get 11)
      (by rw [RegMap.get_zero, BitVec.zero_add]; rfl)) ?_
  refine step (pc' := (rv_pc% KA.riscv_boot [4])) hc
    (regWrite (execSpecF_add cpu _ c _ _ 13 0#5 10 (by decide) r2) (r.get 10)
      (by rw [RegMap.get_zero, BitVec.zero_add]; rfl)) ?_
  refine step (pc' := (rv_pc% KA.riscv_boot [5])) hc
    (regWrite (execSpecF_auipc cpu _ c _ _ (PcRel.hi20 (rv_pc% KA.riscv_boot [4]) serialVA) 10 (by decide) r3) (PcRel.upper (rv_pc% KA.riscv_boot [4]) serialVA)
      (by decide +kernel)) ?_
  refine step (pc' := (rv_pc% KA.riscv_boot [6]))
    (P' := iprop(gprFile cpu r4 ∗ stack (r.get 1) (r.get 11) ∗ F)) hc (store2.memAccess ?_) ?_
  · unfold stack
    iintro ⟨⟨Hra, Hdtb⟩, HF⟩
    iframe Hdtb
    iintro Hdtb
    iframe Hra Hdtb HF
  have add := execSpecF_addi (GF := GF) cpu (DFrac.own 1) c (rv_pc% KA.riscv_boot [6])
    (rv_pc% KA.riscv_boot [7]) (PcRel.lo12 (rv_pc% KA.riscv_boot [4]) serialVA) 14 10 (by decide) r4
  have hit : r4.get 10 + BitVec.signExtend 64 (PcRel.lo12 (rv_pc% KA.riscv_boot [4]) serialVA) = serialVA := by
    change PcRel.upper (rv_pc% KA.riscv_boot [4]) serialVA + BitVec.signExtend 64
      (PcRel.lo12 (rv_pc% KA.riscv_boot [4]) serialVA) = serialVA
    decide +kernel
  refine step (pc' := (rv_pc% KA.riscv_boot [7])) hc (regWrite add serialVA hit) ?_
  exact done cpu _ _ _

omit [BootWindow] in
private theorem port_read (F : IProp GF) :
    F ∗ port 2 ⊢ bytesPointsTo serialPA 1 (DFrac.own 1) 2 ∗
      (bytesPointsTo serialPA 1 (DFrac.own 1) 2 -∗ F ∗ port 2) := by
  unfold port bytesPointsTo ctxBytes
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append,
    Iris.Algebra.BigOpL.bigOpL_cons, Iris.Algebra.BigOpL.bigOpL_nil, BitVec.add_zero,
    show nthByte (n := 4) 2 0 = nthByte (n := 1) 2 0 by decide +kernel]
  iintro ⟨HF, H0, H1, H2, H3, _⟩
  isplitl [H0]
  · isplitl [H0]
    · iexact H0
    iempintro
  iintro ⟨H0, _⟩
  iframe HF H0 H1 H2 H3

/-- The current ELF stores two in the port state. The acquire fence
executes and the SIE test skips the interrupt-masking instruction pair. -/
theorem serialPath (cpu : CPU) (c : MConf) (hc : Config (GF := GF) c)
    (r : RegMap) (ha : r.get 14 = serialVA) (F : IProp GF) :
    path cpu c (rv_pc% KA.riscv_boot [7]) iprop(gprFile cpu r ∗ F ∗ port 2) serialRows (rv_pc% KA.riscv_boot [16])
      iprop(gprFile cpu (serialRegs r) ∗ F ∗ port 2) := by
  let r1 := r.set 10 2
  let r2 := r1.set 11 2
  let r3 := r2.set 15 (lowerMstatus c.mstatus)
  let r4 := r3.set 15 0
  have heq : r4 = serialRegs r := RegMap.set_set_same _ _ _ _
  have load := execSpecF_lbMapped cpu c false KA.rootPPN hc.hok (T cpu) (token cpu)
    (rv_pc% KA.riscv_boot [7]) (rv_pc% KA.riscv_boot [8]) 0 10 14 (by decide) r serialPA (DFrac.own 1) 2#8
    (BootWindow.ram (by decide +kernel)) (by rw [ha]; exact translate cpu hc _ _ _ (Or.inr (Or.inl rfl)))
  rw [show BitVec.signExtend 64 2#8 = 2#64 by decide +kernel] at load
  rw [← heq]
  unfold serialRows
  refine step (pc' := (rv_pc% KA.riscv_boot [8])) hc (load.memAccess (port_read F)) ?_
  refine step (pc' := (rv_pc% KA.riscv_boot [9])) hc
    (regWrite (execSpecF_addi cpu _ c _ _ 2 11 0 (by decide) r1) 2
      (by simp +decide [RegMap.get])) ?_
  refine step (pc' := (rv_pc% KA.riscv_boot [10])) hc
    (((execSpecF_fence_r_rw cpu _ c false hc.hok.1 hc.he _ _ 0 0 r2).frame _).frameL _) ?_
  refine step (pc' := (rv_pc% KA.riscv_boot [11])) hc
    (((execSpecF_btype cpu _ c (rv_pc% KA.riscv_boot [10]) (rv_pc% KA.riscv_boot [11]) 0x108 10 11 (by decide)
      .BNE r2 (by decide +kernel)).frame _).frameL _) ?_
  refine step (pc' := (rv_pc% KA.riscv_boot [12])) hc
    (((execSpecF_csrr_sstatus cpu _ c false hc.hok.1 _ _ 15 (by decide) r2).frame _).frameL _) ?_
  refine step (pc' := (rv_pc% KA.riscv_boot [13])) hc
    (regWrite (execSpecF_andi cpu _ c _ _ 2 15 15 (by decide) r3) 0
      (by exact sie_clear hc)) ?_
  refine step (pc' := (rv_pc% KA.riscv_boot [16])) hc
    (((execSpecF_btype cpu _ c (rv_pc% KA.riscv_boot [13]) (rv_pc% KA.riscv_boot [14]) 8 15 0 (by decide)
      .BEQ r4 (by decide +kernel)).frame _).frameL _) ?_
  exact done cpu _ _ _

def maskRegs (r : RegMap) : RegMap :=
  ((r.set 10 8).set 11 serialVA).set 16 0x100

theorem maskPath (cpu : CPU) (c : MConf) (hc : Config (GF := GF) c)
    (r : RegMap) (ha : r.get 14 = serialVA) (F : IProp GF) :
    path cpu c (rv_pc% KA.riscv_boot [16]) iprop(gprFile cpu r ∗ F) maskRows (rv_pc% KA.riscv_boot [22])
      iprop(gprFile cpu (maskRegs r) ∗ F) := by
  let r1 := r.set 11 (serialVA + 1)
  let r2 := r1.set 10 1
  let r3 := r2.set 10 8
  let r4 := r3.set 16 1
  let r5 := r4.set 11 serialVA
  let r6 := r5.set 16 0x100
  have heq : r6 = maskRegs r := by
    funext i
    by_cases h10 : i = 10#5
    · subst i; rfl
    by_cases h11 : i = 11#5
    · subst i; rfl
    by_cases h16 : i = 16#5
    · subst i; rfl
    simp [maskRegs, r6, r5, r4, r3, r2, r1, RegMap.set, h10, h11, h16]
  rw [← heq]
  unfold maskRows
  refine step (pc' := (rv_pc% KA.riscv_boot [17])) hc
    (regWrite (execSpecF_addi cpu _ c _ _ 1 11 14 (by decide) r) (serialVA + 1)
      (by rw [ha]; rfl)) ?_
  refine step (pc' := (rv_pc% KA.riscv_boot [18])) hc
    (regWrite (execSpecF_andi cpu _ c _ _ 3 10 11 (by decide) r1) 1
      (by simp +decide [r1, RegMap.get, serialVA])) ?_
  refine step (pc' := (rv_pc% KA.riscv_boot [19])) hc
    (regWrite (execSpecF_slli cpu _ c _ _ 3 10 10 (by decide) r2) 8
      (by simp +decide [r2, RegMap.get])) ?_
  refine step (pc' := (rv_pc% KA.riscv_boot [20])) hc
    (regWrite (execSpecF_addi cpu _ c _ _ 1 16 0 (by decide) r3) 1
      (by simp +decide [RegMap.get])) ?_
  refine step (pc' := (rv_pc% KA.riscv_boot [21])) hc
    (regWrite (execSpecF_andi cpu _ c _ _ 0xffc 11 11 (by decide) r4) serialVA
      (by simp +decide [r4, r3, r2, r1, RegMap.get, RegMap.set, serialVA])) ?_
  refine step (pc' := (rv_pc% KA.riscv_boot [22])) hc
    (regWrite (execSpecF_sllw cpu _ c _ _ 16 16 10 (by decide) r5) 0x100
      (by simp +decide [r5, r4, r3, RegMap.get, RegMap.set])) ?_
  exact done cpu _ _ _

def beforeAmo (r : RegMap) : RegMap := maskRegs (serialRegs (prologueRegs r))

theorem beforeAmoPath (cpu : CPU) (c : MConf) (hc : Config (GF := GF) c)
    (r : RegMap) (hsp : r.get 2 = KA.sp) (ra dtb : Addr) :
    path (GF := GF) cpu c entry iprop(gprFile cpu r ∗ stack ra dtb ∗ port 2)
      (prologueRows ++ serialRows ++ maskRows) (rv_pc% KA.riscv_boot [22])
      iprop(gprFile cpu (beforeAmo r) ∗ stack (r.get 1) (r.get 11) ∗ port 2) := by
  exact ((prologuePath cpu c hc r hsp ra dtb _).append
    (serialPath cpu c hc (prologueRegs r) rfl _)).append
    (maskPath cpu c hc (serialRegs (prologueRegs r)) rfl _)

end M0.Rust
