import M0.Runtime.WriteStr.Spec

/-! The debug console calling convention is independent of the first
Rust entry frame. The firmware may return any error and value. -/
namespace M0.Runtime.Format.Console
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped M0.Sbi

set_option maxRecDepth 32768
set_option maxHeartbeats 3800000

variable [platform : Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cpu : CPU} {vec : Addr} {F : IProp GF}

theorem byteCall {K : IProp GF} (hs : Service cpu vec F) (hd : BitVec.extractLsb' 0 2 vec = 0#2)
    {pc : Addr} (hf : fetchOK pc) {img : Image} {c : MConf} {r : RegMap}
    (hc : Config (GF := GF) c) (access : Access cpu c K) (hr : Ready c)
    (h17 : r.get 17 = 0x4442434e) (h16 : r.get 16 = 2) (h10 : (r.get 10).toNat < 256)
    (hw : codeOK img [(pc,call)] = true) :
    windows img [(pc,call)] ∗ sConf cpu (DFrac.own 1) c ∗ clockCells cpu ∗ pcIs cpu pc ∗
      K ∗ gprFile cpu r ∗ trap cpu vec ∗ F ∗
      (∀ err value, Binary.resumeAt K cpu (post c pc) (pc+4)
        iprop(gprFile cpu (resultRegs r err value) ∗ trap cpu vec ∗ F)) ⊢ wpLoop cpu := by
  obtain ⟨hram, heven, hal, hl, hu⟩ := hf
  have h1 := access.high pc (phys pc) (.InstructionFetch ()) (Or.inl rfl)
    ⟨hl, by omega, rfl⟩
  have h2 := access.high (pc + 2) (phys pc + 2) (.InstructionFetch ()) (Or.inl rfl)
    (by
      have he : phys (pc + 2) = phys pc + 2 := by
        simp only [phys, BitVec.sub_eq_add_neg, BitVec.add_assoc]
        rw [BitVec.add_comm (2 : Addr)]
      refine ⟨?_, ?_, he⟩ <;> simp <;> omega)
  simp only [codeOK, MachCSL.Binary.codeOK, Bool.and_true, beq_iff_eq] at hw
  rw [windows, MachCSL.Binary.windows, hw]
  unfold Binary.resumeAt trap
  iintro ⟨⟨Hi, _⟩, Hc, Hclk, Hp, HT, Hr, ⟨%cause, %val, %val2, %inst, Htrap⟩, HF, HΦ⟩
  have hi : imgBytes (phys pc) 4 call.word ⊢ instrX (GF := GF) pc (phys pc) false (.ECALL ()) :=
    call.instrAt pc (phys pc) hram heven hal
  iapply (wpLoop_sT_ecall cpu c hc.hok.1 hc.hmie hc.he hr.delegate
    pc (phys pc) vec 0 cause val val2 inst hd K h1 h2)
  iframe Hc Hclk Hp HT Htrap
  isplitl [Hi]
  · iapply hi; iexact Hi
  inext
  iintro Hc Hclk Hp HT Htrap
  rw [show ecallTcontrol 0 = 0 by decide +kernel]
  iapply (hs c pc r hr heven h17 h16 h10)
  iframe Hc Hclk Hp Htrap Hr HF
  iintro %err %v Hc Hclk Hp Htrap Hr HF
  iapply HΦ $$ %err %v Hc Hclk Hp HT
  iframe Hr HF
  iexists 9, 0, 0, 0
  iexact Htrap

end M0.Runtime.Format.Console
