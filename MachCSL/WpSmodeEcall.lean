import MachCSL.WpSmodeEcallTrap
import MachCSL.WpSmodeSatpU

/-! Supervisor ECALL at a translated instruction address. The cycle
reaches the direct machine trap vector. No firmware behavior is assumed. -/

namespace MachCSL

variable [platform : Board] [TorRam]

open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode Std
open Sail
open Sail.ArchSem (InstructionEffect)
open LeanRV64D LeanRV64D.Functions

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]

set_option maxHeartbeats 4000000
set_option maxRecDepth 65536

/-- An abstract instruction fetch followed by the normal synchronous
trap path. The trapping ECALL does not increment `minstret`. -/
theorem wpLoop_sT_ecall_base (cpu : CPU) (c : MConf) (hok : SConfPhys (GF := GF) c false)
    (hmie : c.mie &&& ~~~c.mideleg = 0#64) (hmd : c.medeleg.getLsbD 9 = false)
    (pc vec tc cause val val2 inst : BitVec 64) (hdir : BitVec.extractLsb' 0 2 vec = 0#2)
    (w : BitVec 32) (T R : IProp GF)
    (hfetch : fetchSpecS cpu (DFrac.own 1) c pc T R (.F_Base w))
    (hdec : decodes32P (GF := GF) cpu (DFrac.own 1) .Supervisor c w (.ECALL ())) :
    confCells cpu (DFrac.own 1) .Supervisor c ∗ clockCells cpu ∗ pcIs cpu pc ∗ T ∗ R ∗
    mTrapCells cpu vec tc cause val val2 inst ∗
    ▷ (confCells cpu (DFrac.own 1) .Machine (ecallConf c pc) -∗ clockCells cpu -∗
      pcIs cpu vec -∗ T -∗ R -∗ mTrapCells cpu vec (ecallTcontrol tc) 9 0 0 0 -∗ wpLoop cpu)
    ⊢ wpLoop cpu := by
  iintro ⟨HmConf, Hclock, Hpc, HT, HR, Htrap, HΦ⟩
  ihave ⟨%mi, %minstret, %mcycle, %mtime, %mip, %wi, Hminstret_increment, Hminstret, Hmcycle, Hmtime, Hmip, Hwritten_event_index⟩ :=
    clockCells_cases _ $$ Hclock
  ihave ⟨HPC, HnextPC⟩ := pcIs_cases _ _ $$ Hpc
  iapply wpLoop_restart
  iintro %tick
  inext
  unfold riscvStep
  iapply swp_wpHart
  conf_cases HmConf
  unfold try_step
  isimp only [bind_assoc]
  swp_refresh_mip
  swp_run 40
  -- `should_inc_minstret`: `minstretcfg` is read only under `mcountinhibit.IR = 0`
  iapply swp_bind
  iapply (swp_gate_hwAny cpu Register.minstretcfg rfl _ ?hm)
  case hm => exact ⟨_, _, rfl⟩
  iframe Hhw
  iintro %mig
  swp_run 40
  swp_triggers
  swp_run 40
  conf_intro HmConf
  iapply swp_bind
  iapply swp_dispatchInterrupt_S (hmie := hmie)
  iframe
  inext
  iintro %ipw HmConf Hmip
  have hd := dispatchS_off c ipw (by simpa using hok.2.1.1)
  try simp only [hd]
  conf_cases HmConf
  swp_run 40
  swp_triggers
  swp_run 40
  iapply swp_bind
  iapply swp_fetch_reentrance_S cpu c.medeleg c.mstatus
  iframe Hmstatus
  iintro %reentrant Hmstatus
  swp_run 40
  conf_intro HmConf
  iapply swp_bind
  iapply (hfetch _)
  iframe
  inext
  iintro HmConf HPC HT HR
  conf_cases HmConf
  swp_run 40
  swp_triggers
  swp_run 40
  conf_intro HmConf
  iapply swp_bind
  iapply (hdec _)
  iframe
  inext
  iintro HmConf
  conf_cases HmConf
  swp_run 40
  conf_intro HmConf
  iapply swp_bind
  iapply (swp_execute_ecall cpu c pc)
  iframe HmConf HPC
  inext
  iintro HmConf HPC
  conf_cases HmConf
  generalize hx : exception_handler = exc
  swp_run 80
  subst hx
  conf_intro HmConf
  iapply swp_bind
  iapply (swp_exception_handler_ecall cpu c hmd pc vec tc cause val val2 inst hdir)
  iframe HmConf Htrap
  inext
  iintro HmConf Htrap
  conf_cases HmConf
  swp_run 80
  swp_triggers
  swp_run 10
  cases tick
  · swp_run 10
    conf_intro HmConf
    ihave Hclock := clockCells_introW _ _ _ _ _ _ _ $$ Hminstret_increment Hminstret Hmcycle Hmtime Hmip Hwritten_event_index
    ihave Hpc := pcIs_introW _ _ $$ HPC HnextPC
    iapply HΦ $$ HmConf Hclock Hpc HT HR Htrap
  · swp_run 10
    conf_intro HmConf
    iapply swp_tick_clock_cells (hp := Or.inl rfl)
    iframe
    inext
    iintro %mcycle' %mtime' %mip' HmConf Hmcycle Hmtime Hmip
    ihave Hclock := clockCells_introW _ _ _ _ _ _ _ $$ Hminstret_increment Hminstret Hmcycle Hmtime Hmip Hwritten_event_index
    ihave Hpc := pcIs_introW _ _ $$ HPC HnextPC
    iapply HΦ $$ HmConf Hclock Hpc HT HR Htrap

/-- The 32-bit instruction may be aligned to either halfword of a word. -/
theorem wpLoop_sT_ecall (cpu : CPU) (c : MConf) (hok : SConfPhys (GF := GF) c false)
    (hmie : c.mie &&& ~~~c.mideleg = 0#64) (hmenv : c.menvcfg = menvcfgS)
    (hmd : c.medeleg.getLsbD 9 = false)
    (pc pa vec tc cause val val2 inst : BitVec 64) (hdir : BitVec.extractLsb' 0 2 vec = 0#2)
    (T : IProp GF) (htr : transSpecX cpu c T pc pa)
    (htr2 : transSpecX cpu c T (pc + 2) (pa + 2)) :
    instrX pc pa false (.ECALL ()) ∗ confCells cpu (DFrac.own 1) .Supervisor c ∗
    clockCells cpu ∗ pcIs cpu pc ∗ T ∗ mTrapCells cpu vec tc cause val val2 inst ∗
    ▷ (confCells cpu (DFrac.own 1) .Machine (ecallConf c pc) -∗ clockCells cpu -∗
      pcIs cpu vec -∗ T -∗ mTrapCells cpu vec (ecallTcontrol tc) 9 0 0 0 -∗ wpLoop cpu)
    ⊢ wpLoop cpu := by
  iintro ⟨HI, HmConf, Hclock, Hpc, HT, Htrap, HΦ⟩
  unfold instrX
  icases HI with ⟨%r, %hr, %_, #HB, %hdec⟩
  cases r with
  | F_Base w =>
    iapply (wpLoop_sT_ecall_base cpu c hok hmie hmd pc vec tc cause val val2 inst hdir
      w T (instrBytesX pc pa (.F_Base w))
      (fetchSpecS_instrBytesX_base cpu c false hok T pc pa htr htr2 w)
      (hdec.2 cpu (DFrac.own 1) c hmenv))
    iframe HmConf Hclock Hpc HT Htrap HB
    inext
    iintro HmConf Hclock Hpc HT _ Htrap
    iapply HΦ $$ HmConf Hclock Hpc HT Htrap
  | F_RVC h => contradiction
  | F_Error e => exact (by simp [decodesTo] at hdec : False).elim
  | F_Ext_Error e => exact (by simp [decodesTo] at hdec : False).elim

end MachCSL
