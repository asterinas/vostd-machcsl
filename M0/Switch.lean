import M0.Identity
import M0.Prefix
import MachCSL.WpSmodeSatp
import MachCSL.WpSmodeCsr

/-! The instruction stream skips the Sv39 fallback when Sv48 reads
back successfully. Record each fetch PC explicitly to check the jump. -/

namespace M0.Switch
open MachCSL LeanRV64D LeanRV64D.Functions Iris Iris.BI Iris.ProofMode
open M0.Bare

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]

/-- Reading SATP returns the WARL result of the preceding write. -/
theorem read_satp (cpu : CPU) (c : MConf) (hok : SConfPhys (GF := GF) c false)
    (pc npc : Addr) (r : RegMap) :
    execSpecPP (GF := GF) cpu (DFrac.own 1) .Supervisor c .Supervisor c
      (.CSRReg (0x180#12, .Regidx 0#5, .Regidx 6#5, .CSRRS)) pc npc npc
      (gprFile cpu r) (gprFile cpu (r.set 6#5 c.satp)) := by
  intro Φ
  iintro ⟨HmConf, HPC, HnextPC, HF, HΦ⟩
  conf_cases HmConf
  obtain ⟨hpmp, hms, hpmm, hlpe⟩ := hok
  obtain ⟨hSIE, hMPRV, hSXL, hMXR, hTSR, hTVM, hFS, hXS, hVS, hSD, hMPP⟩ := hms
  unfold execute
  swp_run 300
  iapply swp_bind
  iapply swp_wX_file (hrd := by decide)
  iframe
  inext
  iintro HF
  swp_run 10
  conf_intro HmConf
  iapply HΦ $$ HmConf HPC HnextPC HF

def enabled (c : MConf) : MConf := { c with satp := PagingMode.sv48.satp 0x80201 }

theorem enabled_ok {c : MConf} (hc : SConfBare (GF := GF) c false) (he : c.menvcfg = menvcfgS) :
    PagingMode.sv48.SConfKpt (GF := GF) (enabled c) 0x80201 false := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨fun i q => hc.1.1 i q, hc.1.2⟩
  all_goals simp only [enabled]; first | decide +kernel | rw [he]; rfl

abbrev Code := List (Addr × Row)

def codeOK (img : Image) : Code → Bool
  | [] => true
  | (pc, i) :: tail => img.word pc.toNat == i.word && codeOK img tail

def windows (img : Image) : Code → IProp GF
  | [] => iprop(emp)
  | (pc, _) :: tail => iprop(imgBytes pc 4 (img.word pc.toNat) ∗ windows img tail)

variable [CurCtx]

def resumeAt (cpu : CPU) (c : MConf) (pc : Addr) (r : RegMap) : IProp GF :=
  iprop(confCells cpu (DFrac.own 1) .Supervisor c -∗ clockCells cpu -∗ pcIs cpu pc -∗
    identityPage cpu -∗ gprFile cpu r -∗ wpLoop cpu)

def path (cpu : CPU) (c : MConf) (pc : Addr) (r : RegMap) (code : Code)
    (cf : MConf) (pf : Addr) (rf : RegMap) : Prop :=
  ∀ img : Image, codeOK img code = true →
    windows img code ∗ confCells cpu (DFrac.own 1) .Supervisor c ∗ clockCells cpu ∗ pcIs cpu pc ∗
    identityPage cpu ∗ gprFile cpu r ∗ resumeAt cpu cf pf rf ⊢ wpLoop (GF := GF) cpu

theorem done (cpu : CPU) (c : MConf) (pc : Addr) (r : RegMap) :
    path (GF := GF) cpu c pc r [] c pc r := by
  intro img _
  unfold resumeAt
  iintro ⟨_, Hc, Hclk, Hp, HT, Hr, HΦ⟩
  iapply HΦ $$ Hc Hclk Hp HT Hr

def fetchOK (cpu : CPU) (c : MConf) (pc : Addr) : Prop :=
  inRam pc 4 ∧ pc.toNat % 2 = 0 ∧
  transSpecX cpu c (identityPage (GF := GF) cpu) pc pc ∧
  transSpecX cpu c (identityPage (GF := GF) cpu) (pc + 2) (pc + 2)

theorem bare_fetch (cpu : CPU) (c : MConf) (hc : SConfBare (GF := GF) c false)
    (pc : Addr) (hr : inRam pc 4 ∧ pc.toNat % 2 = 0 := by decide +kernel) :
    fetchOK (GF := GF) cpu c pc :=
  ⟨hr.1, hr.2, translation cpu c hc _ _ (.InstructionFetch ()) (Or.inl rfl),
    translation cpu c hc _ _ (.InstructionFetch ()) (Or.inl rfl)⟩

def lowPC (va : Addr) : Prop := PagingMode.sv48.canonical va ∧
  PagingMode.sv48.vpnOf va = bootVPN ∧ paOf (pagePpn 3 0 bootVPN) va = va

instance (va : Addr) : Decidable (lowPC va) := by
  unfold lowPC PagingMode.canonical
  infer_instance

theorem paged_fetch (cpu : CPU) (c : MConf)
    (hc : PagingMode.sv48.SConfKpt (GF := GF) c 0x80201 false)
    (pc : Addr) (h : inRam pc 4 ∧ pc.toNat % 2 = 0 ∧ lowPC pc ∧ lowPC (pc + 2) := by decide +kernel) :
    fetchOK (GF := GF) cpu c pc := by
  obtain ⟨hr, ha, ⟨h1, h2, h3⟩, h4, h5, h6⟩ := h
  exact ⟨hr, ha, identity_fetch cpu c hc _ h1 h2 h3, identity_fetch cpu c hc _ h4 h5 h6⟩

theorem step {cpu : CPU} {c c' cf : MConf} {pc pc' pf : Addr} {r r' rf : RegMap}
    {i : Row} {tail : Code} (hc : SConfPhys (GF := GF) c false)
    (hmie : c.mie &&& ~~~c.mideleg = 0#64) (he : c.menvcfg = menvcfgS)
    (hfetch : fetchOK (GF := GF) cpu c pc)
    (hexec : execSpecPP (GF := GF) cpu (DFrac.own 1) .Supervisor c .Supervisor c'
      i.op.ast pc (i.npc pc) pc' iprop(identityPage cpu ∗ gprFile cpu r)
      iprop(identityPage cpu ∗ gprFile cpu r'))
    (htail : path (GF := GF) cpu c' pc' r' tail cf pf rf) :
    path (GF := GF) cpu c pc r ((pc, i) :: tail) cf pf rf := by
  intro img h
  rw [codeOK, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hw, ht⟩ := h
  obtain ⟨hr, ha, h1, h2⟩ := hfetch
  rw [windows, hw]
  iintro ⟨⟨Hw, Hrest⟩, Hc, Hclk, Hp, HT, Hr, HΦ⟩
  iapply (wpLoop_sT_instr cpu c c' hc hmie he .Supervisor (Or.inl rfl)
    pc pc pc' i.rvc i.op.ast (identityPage cpu) _ _ h1 h2 hexec)
  iframe Hc Hclk Hp HT Hr
  isplitl [Hw]
  · iapply (i.instr pc hr ha)
    iexact Hw
  inext
  iintro Hc Hclk Hp ⟨HT, Hr⟩
  iapply (htail img ht)
  iframe Hrest Hc Hclk Hp HT Hr HΦ

end M0.Switch
