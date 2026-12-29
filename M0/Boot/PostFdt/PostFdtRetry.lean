import M0.Boot.Paging.MappedLoop
import M0.Boot.Paging.Token

/-! A guarded retry rule for a block ending with a conditional branch.
The body returns a Boolean. A false result restores the loop invariant,
and a true result continues with the requested exit state. The rule is a
safety proof and permits an unbounded number of failed attempts. -/

namespace M0.Mapped

open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare

set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

variable [platform : Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
  {cpu : CPU} {c : MConf} {pc pc' pf : Addr} {P Q K : IProp GF}

private theorem guardedStep {i : Row} (access : Access cpu c K) (hc : Config (GF := GF) c)
    (hexec : execSpecPP cpu (DFrac.own 1) .Supervisor c .Supervisor c
      i.op.ast pc (i.npc pc) pc' iprop(K ∗ P) iprop(K ∗ Q))
    (hfetch : fetchOK pc)
    (img : Image) (h : codeOK img [(pc, i)] = true) :
    windows img [(pc, i)] ∗ confCells cpu (DFrac.own 1) .Supervisor c ∗ clockCells cpu ∗
    pcIs cpu pc ∗ K ∗ P ∗ ▷ Binary.resumeAt K cpu c pc' Q ⊢ wpLoop cpu := by
  rw [codeOK, MachCSL.Binary.codeOK, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hw, _⟩ := h
  obtain ⟨hr, ha, hal, hl, hu⟩ := hfetch
  have h1 := access.high pc (phys pc) (.InstructionFetch ()) (Or.inl rfl)
    ⟨hl, by omega, rfl⟩
  have h2 := access.high (pc + 2) (phys pc + 2) (.InstructionFetch ()) (Or.inl rfl)
    (by
      have he : phys (pc + 2) = phys pc + 2 := by
        simp only [phys, BitVec.sub_eq_add_neg, BitVec.add_assoc]
        rw [BitVec.add_comm (2 : Addr)]
      refine ⟨?_, ?_, he⟩ <;> simp <;> omega)
  rw [windows, MachCSL.Binary.windows, hw]
  unfold Binary.resumeAt
  iintro ⟨⟨Hw, _⟩, Hc, Hclk, Hp, HT, HP, HΦ⟩
  iapply (wpLoop_sT_instr cpu c c hc.hok.1 hc.hmie hc.he .Supervisor (Or.inl rfl)
    pc (phys pc) pc' i.rvc i.op.ast K P _ h1 h2 hexec)
  iframe Hc Hclk Hp HT HP
  isplitl [Hw]
  · iapply (i.instrAt pc (phys pc) hr ha hal)
    iexact Hw
  inext
  iintro Hc Hclk Hp ⟨HT, HP⟩
  iapply HΦ $$ Hc Hclk Hp HT HP

theorem Access.retry {i : Row} {body : Switch.Code} {J : Bool → IProp GF}
    (access : Access cpu c K) (hc : Config (GF := GF) c)
    (hbody : Binary.path phys K cpu c pc P body pc' iprop(∃ ok : Bool, J ok))
    (hbranch : ∀ ok : Bool, execSpecPP cpu (DFrac.own 1) .Supervisor c .Supervisor c
      i.op.ast pc' (i.npc pc') (if ok then pf else pc)
      iprop(K ∗ J ok) iprop(K ∗ (if ok then Q else P)))
    (hfetch : fetchOK pc' := by decide +kernel) :
    Binary.path phys K cpu c pc P (body ++ [(pc', i)]) pf Q := by
  intro img h
  rw [Binary.codeOK_append, Bool.and_eq_true] at h
  specialize hbody img h.1
  unfold Binary.resumeAt at hbody ⊢
  iintro ⟨#Hw, Hc, Hclk, Hp, HT, HP, HΦ⟩
  iloeb as IH
  icases windows_append img body [(pc', i)] $$ Hw with ⟨Hx, Hy⟩
  iapply hbody
  iframe Hx Hc Hclk Hp HT HP
  iintro Hc Hclk Hp HT ⟨%ok, HJ⟩
  have hs := guardedStep access hc (hbranch ok) hfetch img h.2
  unfold Binary.resumeAt at hs
  iapply hs
  iframe Hy Hc Hclk Hp HT HJ
  inext
  cases ok <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · iintro Hc Hclk Hp HT HP
    iapply IH $$ Hc Hclk Hp HT HP HΦ
  · iexact HΦ

end M0.Mapped
