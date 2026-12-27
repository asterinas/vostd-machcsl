import M0.Boot.Sequence

/-! Compose instruction steps, passing each updated physical word to
the final continuation. The remaining cells must be disjoint from it. -/

namespace M0.Bare
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode

set_option maxHeartbeats 2000000

variable [platform : Board]

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

private theorem take_cells (v : Addr → BitVec 64 → BitVec 64) (xs ys : Stores) :
    cells (GF := GF) v (xs ++ ys) ⊢ cells v xs ∗ cells v ys := by
  induction xs with
  | nil =>
    simp only [List.nil_append, cells]
    iintro H
    iframe H
  | cons w xs ih =>
    obtain ⟨a, w⟩ := w
    simp only [List.cons_append, cells]
    iintro ⟨Hw, H⟩
    icases ih $$ H with ⟨Hx, Hy⟩
    iframe Hw Hx Hy

private theorem join_cells (v : Addr → BitVec 64 → BitVec 64) (xs ys : Stores) :
    cells v xs ∗ cells v ys ⊢ cells (GF := GF) v (xs ++ ys) := by
  induction xs with
  | nil =>
    simp only [List.nil_append, cells]
    iintro ⟨_, H⟩
    iexact H
  | cons w xs ih =>
    obtain ⟨a, w⟩ := w
    simp only [List.cons_append, cells]
    iintro ⟨⟨Hw, Hx⟩, Hy⟩
    iframe Hw
    iapply ih
    iframe Hx Hy

/-- A continuation at a block boundary. Every configuration register,
the clock, the memory token and the whole GPR file are returned. -/
def resume (cpu : CPU) (c : MConf) (pc : Addr) (r : RegMap) (ws : Stores) : IProp GF :=
  iprop(confCells cpu (DFrac.own 1) .Supervisor c -∗ clockCells cpu -∗ pcIs cpu pc -∗
    ctxTok cpu curCtx -∗ gprFile cpu r -∗ cells after ws -∗ wpLoop cpu)

def block (img : Image) (cpu : CPU) (c : MConf) (pc : Addr) (r : RegMap)
    (code : List Row) (endPC : Addr) (endRegs : RegMap) (ws : Stores) : Prop :=
  text img pc code ∗ confCells cpu (DFrac.own 1) .Supervisor c ∗ clockCells cpu ∗ pcIs cpu pc ∗
    ctxTok cpu curCtx ∗ gprFile cpu r ∗ cells (before img) ws ∗ resume cpu c endPC endRegs ws
    ⊢ wpLoop (GF := GF) cpu

theorem verify [TorRam] (img : Image) (cpu : CPU) (c : MConf)
    (hc : SConfBare (GF := GF) c false)
    (hmie : c.mie &&& ~~~c.mideleg = 0#64) (he : c.menvcfg = menvcfgS)
    (pc : Addr) (r : RegMap) (code : List Row)
    (hbin : matchesELF img pc code = true) (hv : checks pc r code = true) :
    block (GF := GF) img cpu c pc r code (finalPC pc code) (finalRegs pc r code) (writes pc r code) := by
  unfold block resume
  induction code generalizing pc r with
  | nil =>
    simp only [finalPC, finalRegs, writes]
    iintro ⟨_, Hc, Hclk, Hp, HT, HR, _, HΦ⟩
    iapply HΦ $$ Hc Hclk Hp HT HR
    unfold cells
    iempintro
  | cons i tail ih =>
    rw [matchesELF, Bool.and_eq_true, beq_iff_eq] at hbin
    rw [checks, Bool.and_eq_true, decide_eq_true_eq] at hv
    obtain ⟨hw, hrest⟩ := hbin
    obtain ⟨⟨hram, hal, hop⟩, hnext⟩ := hv
    have hi := i.instr (GF := GF) pc hram hal
    have hexec := execute_op img cpu c hc pc (i.npc pc) r i.op hop
    have hfetch := fun a => translation cpu c hc (ctxTok cpu curCtx) a (.InstructionFetch ()) (Or.inl rfl)
    simp only [text, hw, writes, finalPC, finalRegs]
    iintro ⟨⟨Hw, Htext⟩, Hc, Hclk, Hp, HT, HR, Hcells, HΦ⟩
    icases take_cells (before img) (i.op.writes r) _ $$ Hcells with ⟨Hold, Htail⟩
    iapply (wpLoop_sT_instr cpu c c hc.1 hmie he .Supervisor (Or.inl rfl)
      pc pc (i.npc pc) i.rvc i.op.ast (ctxTok cpu curCtx) _ _ (hfetch pc) (hfetch (pc + 2))
      hexec)
    iframe Hc Hclk Hp HT HR Hold
    isplitl [Hw]
    · iapply hi
      iexact Hw
    inext
    iintro Hc Hclk Hp ⟨HT, HR, Hnew⟩
    iapply (ih (i.npc pc) (i.op.next pc r) hrest hnext)
    iframe Htext Hc Hclk Hp HT HR Htail
    iintro Hc Hclk Hp HT HR Hmore
    iapply HΦ $$ Hc Hclk Hp HT HR [Hnew Hmore]
    iapply join_cells
    iframe Hnew Hmore

end M0.Bare
