import M0.RustPrologue
import MachCSL.WpSmodeAtomic

/-! From return of the last SBI debug output call to entry of
`Fdt::from_ptr`. SIE was off before the lock, so the instruction pair
to re-enable interrupts is skipped after the release fence and store. -/

namespace M0.Rust

open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode
open M0.Bare M0.Mapped

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def fdtEntry : Addr := 0xffffffff80272aa2
def fdtReturn : Addr := 0xffffffff8026071c
def dtbVA : Addr := 0xffff800087e00000
def resultVA : Addr := 0xffffffff80244fc0
def hartPA : Addr := 0x8028b3a0

def fdtRegs (r : RegMap) : RegMap := ((r.set 11 dtbVA).set 10 resultVA).set 1 fdtReturn

theorem dtb_linear : dtb + (0xffffffffffffffff#64 <<< 47) = dtbVA := by decide +kernel

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def hartSlot (id : BitVec 32) : IProp GF := bytesPointsTo hartPA 4 (DFrac.own 1) id

private theorem port_unlock (F : IProp GF) :
    F ∗ port 0x102 ⊢ bytesPointsTo 0x8028b379 1 (DFrac.own 1) 1 ∗
      (bytesPointsTo 0x8028b379 1 (DFrac.own 1) 0 -∗ F ∗ port 2) := by
  unfold port bytesPointsTo ctxBytes
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append,
    Iris.Algebra.BigOpL.bigOpL_cons, Iris.Algebra.BigOpL.bigOpL_nil, BitVec.add_zero,
    show serialPA + BitVec.ofNat 64 1 = 0x8028b379 by decide +kernel,
    show nthByte (n := 4) 0x102 0 = nthByte (n := 4) 2 0 by decide +kernel,
    show nthByte (n := 4) 0x102 1 = nthByte (n := 1) 1 0 by decide +kernel,
    show nthByte (n := 4) 0x102 2 = nthByte (n := 4) 2 2 by decide +kernel,
    show nthByte (n := 4) 0x102 3 = nthByte (n := 4) 2 3 by decide +kernel,
    show nthByte (n := 4) 2 1 = nthByte (n := 1) 0 0 by decide +kernel]
  iintro ⟨HF, H0, H1, H2, H3, _⟩
  iframe H1
  iintro ⟨H1, _⟩
  iframe HF H0 H1 H2 H3

theorem releasePath (cpu : CPU) (c : MConf) (hc : Config (GF := GF) c)
    (r : RegMap) (ha : r.get 14 = serialVA) (hsie : r.get 15 = 0) (F : IProp GF) :
    path cpu c afterPrint iprop(gprFile cpu r ∗ F ∗ port 0x102)
      releaseRows 0xffffffff80260702 iprop(gprFile cpu r ∗ F ∗ port 2) := by
  have store := execSpecF_sbMapped cpu c false 0x80201 hc.hok (T cpu) (token cpu)
    0xffffffff802606f6 0xffffffff802606fa 1 14 0#5 r 0x8028b379 1 (by decide +kernel)
    (by rw [ha]; exact translate cpu hc _ _ _ (Or.inr (Or.inr (Or.inl rfl))))
  rw [RegMap.get_zero, show BitVec.extractLsb' 0 8 0#64 = 0 by decide] at store
  have b := execSpecF_btype (GF := GF) cpu (DFrac.own 1) c 0xffffffff802606fa 0xffffffff802606fc
    8 15 0#5 (by decide) .BEQ r (by decide +kernel)
  rw [hsie, RegMap.get_zero] at b
  unfold afterPrint releaseRows
  refine step (pc' := 0xffffffff802606f6) hc
    (((execSpecF_fence_rw_w cpu _ c false hc.hok.1 hc.he _ _ 0 0 r).frame _).frameL _) ?_
  refine step (pc' := 0xffffffff802606fa) hc (store.memAccess (port_unlock F)) ?_
  refine step (pc' := 0xffffffff80260702) hc ((b.frame _).frameL _) ?_
  exact done cpu _ _ _

theorem callPath (cpu : CPU) (c : MConf) (hc : Config (GF := GF) c)
    (r : RegMap) (hsp : r.get 2 = stackVA) (hdtb : r.get 12 = dtb) (hh : r.get 13 = 0)
    (id : BitVec 32) (F : IProp GF) :
    path cpu c 0xffffffff80260702 iprop(gprFile cpu r ∗ hartSlot id ∗ F) callRows fdtEntry
      iprop(gprFile cpu (fdtRegs r) ∗ hartSlot 0 ∗ F) := by
  let r1 := r.set 10 0xffffffffffffffff
  let r2 := r1.set 11 0xffffffff8028b704
  let r3 := r2.set 10 0xffff800000000000
  let r4 := r3.set 11 dtbVA
  let r5 := r4.set 10 resultVA
  let r6 := r5.set 1 0xffffffff80272714
  have heq : r6.set 1 fdtReturn = fdtRegs r := by
    funext i
    by_cases h1 : i = 1#5
    · subst i; rfl
    by_cases h10 : i = 10#5
    · subst i; rfl
    by_cases h11 : i = 11#5
    · subst i; rfl
    simp [fdtRegs, r6, r5, r4, r3, r2, r1, RegMap.set, h1, h10, h11]
  have hs : r3.get 11 + BitVec.signExtend 64 0xc9c#12 = 0xffffffff8028b3a0 :=
    by simp +decide [r3, r2, RegMap.set, RegMap.get]
  have store := execSpecF_swMapped cpu c false 0x80201 hc.hok (T cpu) (token cpu)
    0xffffffff8026070a 0xffffffff8026070e 0xc9c#12 11 13 r3 hartPA id
    (by rw [hs]; decide +kernel) (by decide +kernel) (by decide +kernel)
    (by rw [hs]; exact translate cpu hc _ _ _ (Or.inr (Or.inr (Or.inl rfl))))
  rw [show r3.get 13 = 0 from hh, show BitVec.extractLsb' 0 32 (0 : Addr) = 0 by decide] at store
  have hj := execSpecF_jalrImm cpu (DFrac.own 1) c false hc.hok.1
    0xffffffff80260718 fdtReturn 0x38e 1 1 (by decide) r6
  rw [show r6.get 1 = 0xffffffff80272714 by rfl] at hj
  rw [← heq]
  unfold callRows
  refine step (pc' := 0xffffffff80260704) hc
    (regWrite (execSpecF_addi cpu _ c _ _ 0xfff 10 0 (by decide) r) 0xffffffffffffffff
      (by simp +decide [RegMap.get])) ?_
  refine step (pc' := 0xffffffff80260708) hc
    (regWrite (execSpecF_auipc cpu _ c _ _ 0x2b 11 (by decide) r1) 0xffffffff8028b704
      (by decide +kernel)) ?_
  refine step (pc' := 0xffffffff8026070a) hc
    (regWrite (execSpecF_slli cpu _ c _ _ 47 10 10 (by decide) r2) 0xffff800000000000
      (by simp +decide [r2, r1, RegMap.set, RegMap.get])) ?_
  refine step (pc' := 0xffffffff8026070e) (P' := iprop(gprFile cpu r3 ∗ hartSlot 0 ∗ F))
    hc (store.memAccess ?_) ?_
  · unfold hartSlot
    iintro ⟨H, HF⟩
    iframe H
    iintro H
    iframe H HF
  refine step (pc' := 0xffffffff80260712) hc
    (regWrite (execSpecF_add cpu _ c _ _ 11 12 10 (by decide) r3) dtbVA
      (by rw [show r3.get 12 = dtb from hdtb]; exact dtb_linear)) ?_
  refine step (pc' := 0xffffffff80260714) hc
    (regWrite (execSpecF_addi cpu _ c _ _ 64 10 2 (by decide) r4) resultVA
      (by rw [show r4.get 2 = stackVA from hsp]; decide +kernel)) ?_
  refine step (pc' := 0xffffffff80260718) hc
    (regWrite (execSpecF_auipc cpu _ c _ _ 0x12 1 (by decide) r5) 0xffffffff80272714
      (by decide +kernel)) ?_
  refine step (pc' := fdtEntry) hc ((hj.frame _).frameL _) ?_
  exact done cpu _ _ _

/-- Only the registers protected by the SBI ABI are read after printing.
Both output registers may have arbitrary values. -/
structure Preserved (r : RegMap) : Prop where
  sp : r.get 2 = stackVA
  dtbPtr : r.get 12 = dtb
  hart : r.get 13 = 0
  serial : r.get 14 = serialVA
  sie : r.get 15 = 0

theorem afterPath (cpu : CPU) (c : MConf) (hc : Config (GF := GF) c)
    (r : RegMap) (h : Preserved r) (id : BitVec 32) (F : IProp GF) :
    path cpu c afterPrint iprop(gprFile cpu r ∗ hartSlot id ∗ F ∗ port 0x102)
      afterRows fdtEntry iprop(gprFile cpu (fdtRegs r) ∗ hartSlot 0 ∗ F ∗ port 2) := by
  have hx := releasePath cpu c hc r h.serial h.sie iprop(hartSlot id ∗ F)
  have hy := callPath cpu c hc r h.sp h.dtbPtr h.hart id iprop(F ∗ port 2)
  refine path.append (hx.consequence ?_ ?_) hy
  · iintro ⟨Hr, Hh, HF, Hp⟩
    iframe Hr Hh HF Hp
  · iintro ⟨Hr, ⟨Hh, HF⟩, Hp⟩
    iframe Hr Hh HF Hp

end M0.Rust
