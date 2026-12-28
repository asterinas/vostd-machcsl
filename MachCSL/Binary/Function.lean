import MachCSL.Binary.Text

/-! Composable supervisor contracts. The caller chooses the physical
address map and the resources needed to translate instruction and data
accesses. Both halfword translations are proved at each step. -/

namespace MachCSL.Binary

variable [platform : Board]
open LeanRV64D Iris Iris.BI Iris.ProofMode
variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def resumeAt (T : IProp GF) (cpu : CPU) (c : MConf) (pc : Addr) (P : IProp GF) : IProp GF :=
  iprop(confCells cpu (DFrac.own 1) .Supervisor c -∗ clockCells cpu -∗ pcIs cpu pc -∗
    T -∗ P -∗ wpLoop cpu)

/-- A path whose last checkpoint owns a different translation resource.
Instruction fetch still uses the resource at the start of the step. -/
def transition (phys : Addr → Addr) (T U : IProp GF) (cpu : CPU) (c : MConf) (pc : Addr) (P : IProp GF) (code : Code)
    (pf : Addr) (Q : IProp GF) : Prop :=
  ∀ img : Image, codeOK phys img code = true →
    windows phys img code ∗ confCells cpu (DFrac.own 1) .Supervisor c ∗ clockCells cpu ∗ pcIs cpu pc ∗
    T ∗ P ∗ resumeAt U cpu c pf Q ⊢ wpLoop cpu

def path (phys : Addr → Addr) (T : IProp GF) (cpu : CPU) (c : MConf) (pc : Addr) (P : IProp GF) (code : Code)
    (pf : Addr) (Q : IProp GF) : Prop :=
  transition phys T T cpu c pc P code pf Q

variable {phys : Addr → Addr} {T : IProp GF}

theorem done (cpu : CPU) (c : MConf) (pc : Addr) (P : IProp GF) :
    path phys T cpu c pc P [] pc P := by
  intro img _
  unfold resumeAt
  iintro ⟨_, Hc, Hclk, Hp, HT, HP, HΦ⟩
  iapply HΦ $$ Hc Hclk Hp HT HP

theorem stepChange [TorRam] {U : IProp GF} {cpu : CPU} {c : MConf} {pc pc' pf : Addr} {P P' Q : IProp GF}
    {i : Row} {tail : Code} (hok : SConfPhys (GF := GF) c false)
    (hmie : c.mie &&& ~~~c.mideleg = 0#64) (he : c.menvcfg = menvcfgS)
    (hr : inRam (phys pc) 4) (ha : pc.toNat % 2 = 0) (hal : (phys pc).toNat % 4 = pc.toNat % 4)
    (h1 : transSpecX cpu c T pc (phys pc)) (h2 : transSpecX cpu c T (pc + 2) (phys pc + 2))
    (hexec : execSpecPP cpu (DFrac.own 1) .Supervisor c .Supervisor c
      i.op.ast pc (i.npc pc) pc' iprop(T ∗ P) iprop(U ∗ P'))
    (htail : path phys U cpu c pc' P' tail pf Q) :
    transition phys T U cpu c pc P ((pc, i) :: tail) pf Q := by
  intro img h
  rw [codeOK, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hw, ht⟩ := h
  rw [windows]
  iintro ⟨⟨Hw, Hrest⟩, Hc, Hclk, Hp, HT, HP, HΦ⟩
  iapply (wpLoop_sT_instr cpu c c hok hmie he .Supervisor (Or.inl rfl)
    pc (phys pc) pc' i.rvc i.op.ast T P _ h1 h2 hexec)
  iframe Hc Hclk Hp HT HP
  isplitl [Hw]
  · iapply (MachCSL.Binary.text_instr img pc (phys pc) i hw hr ha hal)
    iexact Hw
  inext
  iintro Hc Hclk Hp ⟨HT, HP⟩
  iapply (htail img ht)
  iframe Hrest Hc Hclk Hp HT HP HΦ

theorem step [TorRam] {cpu : CPU} {c : MConf} {pc pc' pf : Addr} {P P' Q : IProp GF}
    {i : Row} {tail : Code} (hok : SConfPhys (GF := GF) c false)
    (hmie : c.mie &&& ~~~c.mideleg = 0#64) (he : c.menvcfg = menvcfgS)
    (hr : inRam (phys pc) 4) (ha : pc.toNat % 2 = 0) (hal : (phys pc).toNat % 4 = pc.toNat % 4)
    (h1 : transSpecX cpu c T pc (phys pc)) (h2 : transSpecX cpu c T (pc + 2) (phys pc + 2))
    (hexec : execSpecPP cpu (DFrac.own 1) .Supervisor c .Supervisor c
      i.op.ast pc (i.npc pc) pc' iprop(T ∗ P) iprop(T ∗ P'))
    (htail : path phys T cpu c pc' P' tail pf Q) :
    path phys T cpu c pc P ((pc, i) :: tail) pf Q :=
  stepChange hok hmie he hr ha hal h1 h2 hexec htail

variable {cpu : CPU} {c : MConf} {pc pc' pf : Addr} {P P' Q : IProp GF}
  {xs ys : Code}

theorem path.append (hx : path phys T cpu c pc P xs pc' P') (hy : path phys T cpu c pc' P' ys pf Q) :
    path phys T cpu c pc P (xs ++ ys) pf Q := by
  intro img h
  rw [codeOK_append, Bool.and_eq_true] at h
  iintro ⟨Hw, Hc, Hclk, Hp, HT, HP, HΦ⟩
  icases windows_append phys img xs ys $$ Hw with ⟨Hx, Hy⟩
  iapply (hx img h.1)
  iframe Hx Hc Hclk Hp HT HP
  unfold resumeAt
  iintro Hc Hclk Hp HT HP
  specialize hy img h.2
  unfold resumeAt at hy
  iapply hy
  iframe Hy Hc Hclk Hp HT HP HΦ

theorem path.frame (hx : path phys T cpu c pc P xs pf Q) (F : IProp GF) :
    path phys T cpu c pc iprop(P ∗ F) xs pf iprop(Q ∗ F) := by
  intro img h
  specialize hx img h
  unfold resumeAt at hx ⊢
  iintro ⟨Hw, Hc, Hclk, Hp, HT, ⟨HP, HF⟩, HΦ⟩
  iapply hx
  iframe Hw Hc Hclk Hp HT HP
  iintro Hc Hclk Hp HT HQ
  iapply HΦ $$ Hc Hclk Hp HT
  iframe HQ HF

theorem path.consequence {A B : IProp GF} (hx : path phys T cpu c pc P xs pf Q)
    (hin : A ⊢ P) (hout : Q ⊢ B) : path phys T cpu c pc A xs pf B := by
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

/-- A function interface exposes the entry and return PCs, its static
instruction windows, and a separation-logic pre- and postcondition. -/
structure Contract (GF : BundledGFunctors) where
  entry : Addr
  pre : IProp GF
  code : Code
  exitPC : Addr
  post : IProp GF

def Contract.Valid (k : Contract GF) (phys : Addr → Addr) (T : IProp GF)
    (cpu : CPU) (c : MConf) : Prop :=
  path phys T cpu c k.entry k.pre k.code k.exitPC k.post

end MachCSL.Binary
