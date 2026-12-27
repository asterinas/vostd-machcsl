import M0.Boot.FirstCall
import MachCSL.InitMemRegs
import MachCSL.WpSmodeEcallTrap

/-! Allocate the supervisor handoff and machine trap resources from one
register map. The PLIC pins stay in the wire invariant. Only immutable
configuration registers are converted to persistent ownership. -/

namespace M0
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace HandoffRegs

/- The generated types come with Boolean comparisons. Prove the laws
needed to turn the firmware profile's comparisons into equalities. -/
deriving instance ReflBEq, LawfulBEq for misaligned_exception, MemoryRegionType, Reservability,
  AtomicSupport, PMAMisalignedExceptions, PMA, PMA_Region, TExtra, TDisabled

private theorem triggers_disabled (x : Vector Trigger 8)
    (h : (x == Vector.replicate 8 (.T_disabled default)) = true) :
    x = Vector.replicate 8 (.T_disabled default) := by
  rw [Vector.beq_eq_decide, decide_eq_true_eq] at h
  apply Vector.ext
  intro i hi
  specialize h i hi
  simp only [Vector.getElem_replicate] at h ⊢
  cases he : x[i] with
  | T_disabled d =>
    rw [he] at h
    change (d == (default : TDisabled)) = true at h
    rw [beq_iff_eq.mp h]
  | _ => rw [he] at h; contradiction

def hardware : List Register :=
  [.misa, .mseccfg, .pma_regions, .htif_tohost_base, .elp, .senvcfg, .scounteren,
   .mstateen0, .sstateen0, .mcountinhibit, .minstretcfg, .mcyclecfg, .hstatus,
   .triggers, .written_trigger_index, .mhpmcounter]

def config : List Register :=
  [.cur_privilege, .hart_state, .mstatus, .mie, .mideleg, .medeleg, .mepc, .satp,
   .menvcfg, .mcounteren, .mtimecmp, .stimecmp, .pmpcfg_n, .pmpaddr_n]

def clocks : List Register :=
  [.minstret_increment, .minstret, .mcycle, .mtime, .mip, .written_event_index]

def control : List Register := [.PC, .nextPC, .tlb]

def integers : List Register :=
  [.x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15,
   .x16, .x17, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28,
   .x29, .x30, .x31]

def traps : List Register := [.mtvec, .tcontrol, .mcause, .mtval, .mtval2, .mtinst]

def needed : List Register :=
  hardware ++ (config ++ (clocks ++ (control ++ (integers ++ traps))))

theorem disjoint : (Register.sig_seip :: Register.sig_meip :: needed).Nodup := by
  decide +kernel

variable [platform : Board]
variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]

private theorem frozen (cpu : CPU) (f : RegFile) (hp : pins f = true) :
    regGroup cpu f hardware ⊢@{IProp GF} |==> hwConfig cpu := by
  simp only [pins, Bool.and_eq_true, and_assoc, beq_iff_eq, Option.isNone_iff_eq_none] at hp
  obtain ⟨_, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hp
  have ht := triggers_disabled _ h10
  let ctr : HwCounters := ⟨f .mcountinhibit, f .minstretcfg, f .mcyclecfg, f .mhpmcounter, f .scounteren⟩
  refine BI.Entails.trans ?_ (hwConfig_intro cpu ctr)
  simp only [hardware, regGroup_cons, regGroup_nil, ctr, h1, h2, h3, h4, h5, h6, h7, h8, h9, ht, h11]
  repeat (first | exact sep_emp.1 | refine sep_mono_right ?_)

private theorem ready_conf (cpu : CPU) (f : RegFile) (p : Privilege)
    (hs : pins f = true) (hpriv : f .cur_privilege = p) :
    regGroup cpu f config ∗ hwConfig cpu ⊢@{IProp GF}
      confCells cpu (DFrac.own 1) p (MConf.ofRegs f) := by
  have hactive : f .hart_state = HartState.HART_ACTIVE () := by
    simp only [pins, Bool.and_eq_true, and_assoc] at hs
    have ha := hs.1
    cases he : f .hart_state <;> rw [he] at ha
    contradiction
  simp only [config, regGroup_cons, regGroup_nil, hpriv, hactive, confCells, MConf.ofRegs]
  iintro ⟨⟨Hp, Hhs, Hms, Hie, Hid, Hed, Hep, Hsat, Henv, Hce, Hmt, Hst, Hpm, Hpa, _⟩, Hhw⟩
  iframe Hp Hhs Hms Hie Hid Hed Hep Hsat Henv Hce Hmt Hst Hpm Hpa Hhw

private theorem clocks_intro (cpu : CPU) (f : RegFile) :
    regGroup cpu f clocks ⊢@{IProp GF} clockCells cpu := by
  unfold clockCells
  simp only [clocks, regGroup_cons, regGroup_nil]
  iintro H
  iexists f .minstret_increment, f .minstret, f .mcycle, f .mtime, f .mip, f .written_event_index
  icases H with ⟨Ha, Hb, Hc, Hd, He, Hf, _⟩
  iframe Ha Hb Hc Hd He Hf

private theorem control_intro (cpu : CPU) (f : RegFile) (hn : f .nextPC = f .PC) :
    regGroup cpu f control ⊢@{IProp GF} pcIs cpu (f .PC) ∗ Register.tlb ↦ᵣ[cpu] (f .tlb) := by
  simp only [control, regGroup_cons, regGroup_nil, pcIs, hn]
  iintro ⟨Hp, Hn, Htlb, _⟩
  iframe Hp Hn Htlb

private theorem integers_intro (cpu : CPU) (f : RegFile) :
    regGroup cpu f integers ⊢@{IProp GF} gprFile cpu (handoffRegs f) := by
  refine BI.Entails.trans ?_ (gprFile_gprCells cpu (handoffRegs f)).2
  rw [handoff_gprs]
  simp only [integers, regGroup_cons, regGroup_nil, hartGprs, gprCells]
  repeat (first | exact sep_emp.1 | refine sep_mono_right ?_)

private theorem traps_intro (cpu : CPU) (f : RegFile) :
    regGroup cpu f traps ⊢@{IProp GF}
      mTrapCells cpu (f .mtvec) (f .tcontrol) (f .mcause) (f .mtval) (f .mtval2) (f .mtinst) := by
  simp only [traps, regGroup_cons, regGroup_nil, mTrapCells]
  repeat (first | exact sep_emp.1 | refine sep_mono_right ?_)

end HandoffRegs
open HandoffRegs
variable [platform : Board]
variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]

/-- All registers outside the instruction rules' working set, with the
two wire pins still excluded. -/
def unusedRegs (cpu : CPU) (f : RegFile) : IProp GF :=
  regPool cpu f (fun r => notPin r ∧ r ∉ needed)

/-- The initial instruction resources at either privilege level. The
trap registers are kept separately for programming the direct vector. -/
def hartCells [CurCtx] (cpu : CPU) (f : RegFile) (p : Privilege) : IProp GF := iprop%
  confCells cpu (DFrac.own 1) p (MConf.ofRegs f) ∗ clockCells cpu ∗
  pcIs cpu (f .PC) ∗ ctxTok cpu curCtx ∗ Register.tlb ↦ᵣ[cpu] (f .tlb) ∗
  gprFile cpu (handoffRegs f)

theorem init_hartCells [CurCtx] (cpu : CPU) (f : RegFile) (p : Privilege)
    (hp : pins f = true) (hpriv : f .cur_privilege = p) (hnpc : f .nextPC = f .PC) :
    regCellsNoPins (regName (GF := GF) cpu) f ∗ ctxTok cpu curCtx ⊢@{IProp GF}
      |==> (hartCells cpu f p ∗
        mTrapCells cpu (f .mtvec) (f .tcontrol) (f .mcause) (f .mtval) (f .mtval2) (f .mtinst) ∗
        unusedRegs cpu f) := by
  have hd := HandoffRegs.disjoint
  simp only [List.nodup_cons] at hd
  obtain ⟨hs, hm, hn⟩ := hd
  have hpin : ∀ r ∈ needed, notPin r := by
    intro r hr
    exact ⟨fun he => hs (List.mem_cons_of_mem _ (he ▸ hr)), fun he => hm (he ▸ hr)⟩
  have htake := regPool_take (GF := GF) cpu f needed hn hpin
  unfold needed at htake
  unfold hartCells unusedRegs needed
  iintro ⟨Hreg, HT⟩
  ihave H := regPool_init cpu f $$ Hreg
  icases htake $$ H with ⟨H, Hrest⟩
  icases regGroup_append cpu f hardware _ $$ H with ⟨Hhw, H⟩
  icases regGroup_append cpu f config _ $$ H with ⟨Hconf, H⟩
  icases regGroup_append cpu f clocks _ $$ H with ⟨Hclk, H⟩
  icases regGroup_append cpu f control _ $$ H with ⟨Hctrl, H⟩
  icases regGroup_append cpu f integers traps $$ H with ⟨Hint, Htrap⟩
  imod frozen cpu f hp $$ Hhw with Hhw
  ihave Hconf := ready_conf cpu f p hp hpriv $$ [Hconf Hhw]
  · iframe Hconf Hhw
  ihave Hclk := clocks_intro cpu f $$ Hclk
  icases control_intro cpu f hnpc $$ Hctrl with ⟨Hpc, Htlb⟩
  ihave Hfile := integers_intro cpu f $$ Hint
  ihave Htrap := traps_intro cpu f $$ Htrap
  imodintro
  iframe Hconf Hclk Hpc HT Htlb Hfile Htrap Hrest

/-- Start with the register map after the firmware handoff, along with
the context token. Splitting it once rules out aliases between supervisor
state, trap state, and remaining registers. -/
theorem init_startCells [CurCtx] (cpu : CPU) (f : RegFile) {hartId blob : BitVec 64} (h : HandoffAt f hartId blob) :
    regCellsNoPins (regName (GF := GF) cpu) f ∗ ctxTok cpu curCtx ⊢@{IProp GF}
      |==> (startCells cpu f ∗
        mTrapCells cpu (f .mtvec) (f .tcontrol) (f .mcause) (f .mtval) (f .mtval2) (f .mtinst) ∗
        unusedRegs cpu f) := by
  obtain ⟨_, hp, hn, hs, _⟩ := h
  have hpriv : f .cur_privilege = Privilege.Supervisor := by
    cases he : f .cur_privilege <;> rw [he] at hp <;> first | rfl | contradiction
  exact init_hartCells cpu f .Supervisor hs hpriv hn

end M0
