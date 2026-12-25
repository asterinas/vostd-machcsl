import M0.MappedAddr

/-! Composable supervisor paths on the high bootstrap mapping. The
physical code check is deliberately separate from execution. In particular,
a branch can change the PC only by proving its Sail execution rule. -/

namespace M0.Mapped
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare

set_option maxHeartbeats 1200000

def codeOK (img : Image) : Switch.Code → Bool
  | [] => true
  | (pc, i) :: tail => img.word (phys pc).toNat == i.word && codeOK img tail

theorem codeOK_append (img : Image) (xs ys : Switch.Code) :
    codeOK img (xs ++ ys) = (codeOK img xs && codeOK img ys) := by
  induction xs with
  | nil => simp [codeOK]
  | cons x xs ih => cases x; simp only [List.cons_append, codeOK, ih, Bool.and_assoc]

def fetchOK (pc : Addr) : Prop :=
  inRam (phys pc) 4 ∧ pc.toNat % 2 = 0 ∧ (phys pc).toNat % 4 = pc.toNat % 4 ∧
  0xffffffff80200000 ≤ pc.toNat ∧ pc.toNat + 4 ≤ 0xffffffff80400000

instance (pc : Addr) : Decidable (fetchOK pc) := by unfold fetchOK; infer_instance

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]

def windows (img : Image) : Switch.Code → IProp GF
  | [] => iprop(emp)
  | (pc, _) :: tail => iprop(imgBytes (phys pc) 4 (img.word (phys pc).toNat) ∗ windows img tail)

instance windows_persistent (img : Image) (xs : Switch.Code) :
    Persistent (windows (GF := GF) img xs) := by
  induction xs with
  | nil => rw [windows]; infer_instance
  | cons x xs ih => cases x; rw [windows]; infer_instance

theorem windows_append (img : Image) (xs ys : Switch.Code) :
    windows (GF := GF) img (xs ++ ys) ⊢ windows img xs ∗ windows img ys := by
  induction xs with
  | nil =>
    rw [List.nil_append, windows]
    iintro H
    iframe H
  | cons x xs ih =>
    cases x
    rw [List.cons_append, windows, windows]
    iintro ⟨Hx, Hxs⟩
    icases ih $$ Hxs with ⟨Ha, Hb⟩
    iframe Hx Ha Hb

variable [CurCtx]

def resumeAt (cpu : CPU) (c : MConf) (pc : Addr) (P : IProp GF) : IProp GF :=
  iprop(confCells cpu (DFrac.own 1) .Supervisor c -∗ clockCells cpu -∗ pcIs cpu pc -∗
    T cpu -∗ P -∗ wpLoop cpu)

def path (cpu : CPU) (c : MConf) (pc : Addr) (P : IProp GF) (code : Switch.Code)
    (pf : Addr) (Q : IProp GF) : Prop :=
  ∀ img : Image, codeOK img code = true →
    windows img code ∗ confCells cpu (DFrac.own 1) .Supervisor c ∗ clockCells cpu ∗ pcIs cpu pc ∗
    T cpu ∗ P ∗ resumeAt cpu c pf Q ⊢ wpLoop cpu

theorem done (cpu : CPU) (c : MConf) (pc : Addr) (P : IProp GF) :
    path cpu c pc P [] pc P := by
  intro img _
  unfold resumeAt
  iintro ⟨_, Hc, Hclk, Hp, HT, HP, HΦ⟩
  iapply HΦ $$ Hc Hclk Hp HT HP

theorem step {cpu : CPU} {c : MConf} {pc pc' pf : Addr} {P P' Q : IProp GF}
    {i : Row} {tail : Switch.Code} (hc : Config (GF := GF) c)
    (hexec : execSpecPP cpu (DFrac.own 1) .Supervisor c .Supervisor c
      i.op.ast pc (i.npc pc) pc' iprop(T cpu ∗ P) iprop(T cpu ∗ P'))
    (htail : path cpu c pc' P' tail pf Q) (hfetch : fetchOK pc := by decide +kernel) :
    path cpu c pc P ((pc, i) :: tail) pf Q := by
  intro img h
  rw [codeOK, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hw, ht⟩ := h
  obtain ⟨hr, ha, hal, hl, hu⟩ := hfetch
  have h1 := translate cpu hc pc (phys pc) (.InstructionFetch ()) (Or.inl rfl)
    ⟨hl, by omega, rfl⟩
  have h2 := translate cpu hc (pc + 2) (phys pc + 2) (.InstructionFetch ()) (Or.inl rfl)
    (by
      have he : phys (pc + 2) = phys pc + 2 := by
        simp only [phys, BitVec.sub_eq_add_neg, BitVec.add_assoc]
        rw [BitVec.add_comm (2 : Addr)]
      refine ⟨?_, ?_, he⟩ <;> simp <;> omega)
  rw [windows, hw]
  iintro ⟨⟨Hw, Hrest⟩, Hc, Hclk, Hp, HT, HP, HΦ⟩
  iapply (wpLoop_sT_instr cpu c c hc.hok.1 hc.hmie hc.he .Supervisor (Or.inl rfl)
    pc (phys pc) pc' i.rvc i.op.ast (T cpu) P _ h1 h2 hexec)
  iframe Hc Hclk Hp HT HP
  isplitl [Hw]
  · iapply (i.instrAt pc (phys pc) hr ha hal)
    iexact Hw
  inext
  iintro Hc Hclk Hp ⟨HT, HP⟩
  iapply (htail img ht)
  iframe Hrest Hc Hclk Hp HT HP HΦ

variable {cpu : CPU} {c : MConf} {pc pc' pf : Addr} {P P' Q : IProp GF}
  {xs ys : Switch.Code}

theorem path.append (hx : path cpu c pc P xs pc' P') (hy : path cpu c pc' P' ys pf Q) :
    path cpu c pc P (xs ++ ys) pf Q := by
  intro img h
  rw [codeOK_append, Bool.and_eq_true] at h
  iintro ⟨Hw, Hc, Hclk, Hp, HT, HP, HΦ⟩
  icases windows_append img xs ys $$ Hw with ⟨Hx, Hy⟩
  iapply (hx img h.1)
  iframe Hx Hc Hclk Hp HT HP
  unfold resumeAt
  iintro Hc Hclk Hp HT HP
  specialize hy img h.2
  unfold resumeAt at hy
  iapply hy
  iframe Hy Hc Hclk Hp HT HP HΦ

theorem path.frame (hx : path cpu c pc P xs pf Q) (F : IProp GF) :
    path cpu c pc iprop(P ∗ F) xs pf iprop(Q ∗ F) := by
  intro img h
  specialize hx img h
  unfold resumeAt at hx ⊢
  iintro ⟨Hw, Hc, Hclk, Hp, HT, ⟨HP, HF⟩, HΦ⟩
  iapply hx
  iframe Hw Hc Hclk Hp HT HP
  iintro Hc Hclk Hp HT HQ
  iapply HΦ $$ Hc Hclk Hp HT
  iframe HQ HF

theorem path.consequence {A B : IProp GF} (hx : path cpu c pc P xs pf Q)
    (hin : A ⊢ P) (hout : Q ⊢ B) : path cpu c pc A xs pf B := by
  intro img h
  specialize hx img h
  unfold resumeAt at hx ⊢
  iintro ⟨Hw, Hc, Hclk, Hp, HT, HA, HΦ⟩
  iapply hx
  iframe Hw Hc Hclk Hp HT
  isplitl [HA]
  · iapply hin; iexact HA
  iintro Hc Hclk Hp HT HQ
  iapply HΦ $$ Hc Hclk Hp HT
  iapply hout
  iexact HQ

end M0.Mapped
