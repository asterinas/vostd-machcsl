import M0.Boot.Live
import M0.Boot.Firmware.SbiFirmware
import M0.Boot.RustEntry

/-! A real S to M trap followed by the caller's machine-mode service.
Only the calling convention is used for returning a0 and a1. -/

namespace M0.Sbi
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def LiveAt (hid blob : Addr) (r : RegMap) : Prop := Rust.PreservedAt r hid blob ∧ r.get 17 = 0x4442434e ∧ bootGP r

abbrev Live := LiveAt 0 dtb

theorem LiveAt.result {hid blob : Addr} {r : RegMap} (h : LiveAt hid blob r) (err value : Addr) :
    LiveAt hid blob (resultRegs r err value) :=
  ⟨⟨h.1.sp, h.1.dtbPtr, h.1.hart, h.1.serial, h.1.sie⟩, h.2.1, h.2.2⟩

/-- Along the print loop only the two service results and the function
selector can be written. The selector is always set to 2. -/
def Returns (initial final : RegMap) : Prop :=
  ∀ j, j ≠ 10 → j ≠ 11 → final j = (initial.set 16 2) j

theorem Returns.trans {r s t : RegMap} (a : Returns r s) (b : Returns s t) : Returns r t := by
  intro j h k
  rw [b j h k]
  by_cases hj : j = 16
  · simp [hj]
  simpa only [RegMap.set, ite_eq_right hj] using a j h k

theorem Returns.result {r : RegMap} (h : r.get 16 = 2) (err value : Addr) :
    Returns r (resultRegs r err value) := by
  intro j h₁ h₂
  change r 16 = 2 at h
  simp only [resultRegs, RegMap.set, ite_eq_right h₁, ite_eq_right h₂]
  split
  · subst j
    exact h
  rfl

variable [platform : Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]

theorem post_config [TorRam] {c : MConf} (hc : Config (GF := GF) c) (h : Ready c) (pc : Addr) :
    Config (GF := GF) (post c pc) := by
  refine ⟨⟨⟨?_, ?_, hc.hok.1.2.2⟩, hc.hok.2⟩, hc.hmie, hc.he⟩
  · exact fun i q => pmpPassesS_ent0 i q _ h.pmp
  · change smFacts 0xa00000080 false
    unfold smFacts
    decide +kernel

def trap (cpu : CPU) (vec : Addr) : IProp GF := iprop%
  ∃ cause val val2 inst, mTrapCells cpu vec 0 cause val val2 inst

variable [CurCtx]

def resume (initial : RegMap) (hid blob : Addr) (cpu : CPU) (vec : Addr) (F : IProp GF) (c : MConf) (pc : Addr) : IProp GF := iprop%
  ∀ r, ⌜LiveAt hid blob r⌝ -∗ ⌜Returns initial r⌝ -∗ sConf cpu (DFrac.own 1) c -∗ clockCells cpu -∗ pcIs cpu pc -∗
    T cpu -∗ gprFile cpu r -∗ trap cpu vec -∗ F -∗ wpLoop cpu

/-- A small block returning from its final ECALL at address `last`.
The input may include a specific argument in addition to the live GPRs. -/
def block (hid blob : Addr) (cpu : CPU) (vec : Addr) (F : IProp GF) (pc last : Addr)
    (code : Switch.Code) (pre : RegMap → Prop := LiveAt hid blob) : Prop :=
  ∀ (img : Image) (c : MConf) (r : RegMap), Config (GF := GF) c → Ready c → pre r →
    codeOK img code = true →
    windows img code ∗ sConf cpu (DFrac.own 1) c ∗ clockCells cpu ∗ pcIs cpu pc ∗
    T cpu ∗ gprFile cpu r ∗ trap cpu vec ∗ F ∗ resume r hid blob cpu vec F (post c last) (last + 4)
      ⊢ wpLoop cpu

def ArgsAt (hid blob : Addr) (r : RegMap) : Prop := LiveAt hid blob r ∧ r.get 16 = 2 ∧ (r.get 10).toNat < 256

abbrev Args := ArgsAt 0 dtb

variable [BootWindow] {hid blob : Addr} {cpu : CPU} {vec : Addr} {F : IProp GF}

theorem single (hs : Service cpu vec F) (hd : BitVec.extractLsb' 0 2 vec = 0#2)
    (pc : Addr) (hf : fetchOK pc) :
    block hid blob cpu vec F pc pc [(pc, call)] (ArgsAt hid blob) := by
  intro img c r hc hr ha hw
  obtain ⟨hlive, h16, h10⟩ := ha
  obtain ⟨hram, heven, hal, hl, hu⟩ := hf
  have h1 := translate cpu hc pc (phys pc) (.InstructionFetch ()) (Or.inl rfl)
    ⟨hl, by omega, rfl⟩
  have h2 := translate cpu hc (pc + 2) (phys pc + 2) (.InstructionFetch ()) (Or.inl rfl)
    (by
      have he : phys (pc + 2) = phys pc + 2 := by
        simp only [phys, BitVec.sub_eq_add_neg, BitVec.add_assoc]
        rw [BitVec.add_comm (2 : Addr)]
      refine ⟨?_, ?_, he⟩ <;> simp <;> omega)
  simp only [codeOK, MachCSL.Binary.codeOK, Bool.and_true, beq_iff_eq] at hw
  rw [windows, MachCSL.Binary.windows, hw]
  unfold resume trap
  iintro ⟨⟨Hi, _⟩, Hc, Hclk, Hp, HT, Hr, ⟨%cause, %val, %val2, %inst, Htrap⟩, HF, HΦ⟩
  have hi : imgBytes (phys pc) 4 call.word ⊢ instrX (GF := GF) pc (phys pc) false (.ECALL ()) :=
    call.instrAt pc (phys pc) hram heven hal
  iapply (wpLoop_sT_ecall cpu c hc.hok.1 hc.hmie hc.he hr.delegate
    pc (phys pc) vec 0 cause val val2 inst hd (T cpu) h1 h2)
  iframe Hc Hclk Hp HT Htrap
  isplitl [Hi]
  · iapply hi; iexact Hi
  inext
  iintro Hc Hclk Hp HT Htrap
  rw [show ecallTcontrol 0 = 0 by decide +kernel]
  iapply (hs c pc r hr heven hlive.2.1 h16 h10)
  iframe Hc Hclk Hp Htrap Hr HF
  iintro %err %v Hc Hclk Hp Htrap Hr HF
  iapply HΦ $$ %(resultRegs r err v) %(hlive.result err v) %(Returns.result h16 err v) Hc Hclk Hp HT Hr [Htrap] HF
  iexists 9, 0, 0, 0
  iexact Htrap

theorem block.append {pc middle last : Addr} {xs ys : Switch.Code} {pre : RegMap → Prop}
    (hx : block hid blob cpu vec F pc middle xs pre)
    (hy : block hid blob cpu vec F (middle + 4) last ys) :
    block hid blob cpu vec F pc last (xs ++ ys) pre := by
  intro img c r hc hr ha hw
  rw [codeOK_append, Bool.and_eq_true] at hw
  specialize hx img c r hc hr ha hw.1
  unfold resume at hx
  iintro ⟨Hw, Hc, Hclk, Hp, HT, Hr, Htrap, HF, HΦ⟩
  icases windows_append img xs ys $$ Hw with ⟨Hx, Hy⟩
  iapply hx
  iframe Hx Hc Hclk Hp HT Hr Htrap HF
  iintro %r' %ha' %hret Hc Hclk Hp HT Hr Htrap HF
  iapply (hy img (post c middle) r' (post_config hc hr middle) (hr.postReady middle) ha' hw.2)
  rw [show post (post c middle) last = post c last by rfl]
  iframe Hy Hc Hclk Hp HT Hr Htrap HF
  unfold resume
  iintro %t %ht %hnext
  iapply HΦ $$ %t %ht %(hret.trans hnext)

end M0.Sbi
