import MachCSL.WpMmodeCsr
import MachCSL.WpSmodeSatpU
import MachCSL.WpMmodeMret

/-! Machine-mode firmware fetches physical instructions directly.
The instruction resources contain the physical image bytes and decode
evidence. No supervisor page-table claim is needed at those addresses. -/

namespace MachCSL

variable [platform : Board]

open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode Std
open Sail
open Sail.ArchSem (InstructionEffect)
open LeanRV64D LeanRV64D.Functions

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]

set_option maxRecDepth 65536

theorem fetchSpec_instrBytesPhys_base (cpu : CPU) (dq : DFrac) (c : MConf) (hok : MConf.ok (GF := GF) c)
    (pc : BitVec 64) (w : BitVec 32) :
    fetchSpec (GF := GF) cpu dq c pc (instrBytesX pc pc (FetchResult.F_Base w)) (FetchResult.F_Base w) := by
  intro Φ
  iintro ⟨HmConf, HPC, #HB, HΦ⟩
  simp only [instrBytesX]
  icases +keep HB with ⟨%hgeo, #Hbytes⟩
  obtain ⟨hram, hal2, _, hc⟩ := hgeo
  have h4 : pc.toNat % 4 = 0 ∨ pc.toNat % 4 = 2 := by omega
  rcases h4 with h4 | h4
  · iapply (fetchSpec_base4 cpu dq c hok pc w hram h4 hc Φ)
    iframe
    iframe #
    inext
    iintro HmConf HPC _
    iapply HΦ $$ HmConf HPC HB
  · have hw := append_extract_self w
    have hf := fetchSpec_base2 (GF := GF) cpu dq c hok pc (BitVec.extractLsb' 0 16 w)
      (BitVec.extractLsb' 16 16 w) hram h4 hc
    rw [hw] at hf
    ihave #Hsplit := imgBytes_split4 pc w $$ Hbytes
    icases Hsplit with ⟨#Hlo, #Hhi⟩
    iapply (hf Φ)
    iframe
    iframe #
    inext
    iintro HmConf HPC _
    iapply HΦ $$ HmConf HPC HB

theorem fetchSpec_instrBytesPhys_rvc (cpu : CPU) (dq : DFrac) (c : MConf) (hok : MConf.ok (GF := GF) c)
    (pc : BitVec 64) (h : BitVec 16) :
    fetchSpec (GF := GF) cpu dq c pc (instrBytesX pc pc (FetchResult.F_RVC h)) (FetchResult.F_RVC h) := by
  intro Φ
  iintro ⟨HmConf, HPC, #HB, HΦ⟩
  simp only [instrBytesX]
  icases +keep HB with ⟨%hgeo, ⟨%h4, %w, %hw, #Hbytes⟩ | ⟨%h4, #Hbytes⟩⟩
  · obtain ⟨hram, hal2, _, hc⟩ := hgeo
    have hf := fetchSpec_rvc4 (GF := GF) cpu dq c hok pc w hram h4 (hw ▸ hc)
    rw [hw] at hf
    iapply (hf Φ)
    iframe
    iframe #
    inext
    iintro HmConf HPC _
    iapply HΦ $$ HmConf HPC HB
  · obtain ⟨hram, hal2, _, hc⟩ := hgeo
    have hram2 : inRam pc 2 := by simp only [inRam] at *; omega
    iapply (fetchSpec_rvc2' cpu dq c hok pc h hram2 h4 hc Φ)
    iframe
    iframe #
    inext
    iintro HmConf HPC _
    iapply HΦ $$ HmConf HPC HB

/-- Execute one machine-mode instruction directly from physical memory. -/
theorem wpLoop_m_instrPhysClk (cpu : CPU) (dq : DFrac) (c : MConf) (p' : Privilege)
    (hp' : p' = Privilege.Machine ∨ p' = Privilege.Supervisor) (c' : MConf) (hok : MConf.ok (GF := GF) c)
    (pc npc : BitVec 64) (is_rvc : Bool)
    (i : instruction) (P Q : IProp GF)
    (hexec : execSpecClk cpu dq c p' c' i pc (pc + instrLen is_rvc) npc P Q) :
    instrX pc pc is_rvc i ∗ mConf cpu dq c ∗ clockCells cpu ∗ pcIs cpu pc ∗ P ∗
    ▷ (confCells cpu dq p' c' -∗ clockCells cpu -∗ pcIs cpu npc -∗ Q -∗ wpLoop cpu)
    ⊢ wpLoop cpu := by
  iintro ⟨HI, HmConf, Hclock, Hpc, HP, HΦ⟩
  unfold instrX
  icases HI with ⟨%r, %hr, %hwf, #HB, %hdec⟩
  cases r with
  | F_Base w =>
    simp only [fetchIsRvc] at hr
    subst hr
    simp only [instrLen] at hexec
    iapply (wpLoop_m_base cpu dq c p' hp' c' hok pc npc w i (instrBytesX pc pc (FetchResult.F_Base w)) P Q
      (fetchSpec_instrBytesPhys_base cpu dq c hok pc w) (hdec.1 cpu dq c) hexec)
    iframe
    iframe #
    inext
    iintro HmConf Hclock Hpc _ HQ
    iapply HΦ $$ HmConf Hclock Hpc HQ
  | F_RVC h =>
    obtain ⟨i₀, hdec16, hexp⟩ := hdec
    simp only [fetchIsRvc] at hr
    subst hr
    simp only [instrLen] at hexec
    iapply (wpLoop_m_rvc cpu dq c p' hp' c' hok pc npc h i₀ i (instrBytesX pc pc (FetchResult.F_RVC h)) P Q
      (fetchSpec_instrBytesPhys_rvc cpu dq c hok pc h) (hdec16.1 cpu dq c) hexp hexec)
    iframe
    iframe #
    inext
    iintro HmConf Hclock Hpc _ HQ
    iapply HΦ $$ HmConf Hclock Hpc HQ
  | F_Error e => exact (by simp [decodesTo] at hdec : False).elim
  | F_Ext_Error e => exact (by simp [decodesTo] at hdec : False).elim

/-- The cycle for an execute stage that does not touch the clock cells. -/
theorem wpLoop_m_instrPhys (cpu : CPU) (dq : DFrac) (c : MConf) (p' : Privilege)
    (hp' : p' = Privilege.Machine ∨ p' = Privilege.Supervisor) (c' : MConf) (hok : MConf.ok (GF := GF) c)
    (pc npc : BitVec 64) (is_rvc : Bool)
    (i : instruction) (P Q : IProp GF)
    (hexec : execSpecP cpu dq c p' c' i pc (pc + instrLen is_rvc) npc P Q) :
    instrX pc pc is_rvc i ∗ mConf cpu dq c ∗ clockCells cpu ∗ pcIs cpu pc ∗ P ∗
    ▷ (confCells cpu dq p' c' -∗ clockCells cpu -∗ pcIs cpu npc -∗ Q -∗ wpLoop cpu)
    ⊢ wpLoop cpu :=
  wpLoop_m_instrPhysClk cpu dq c p' hp' c' hok pc npc is_rvc i P Q hexec.clk

set_option maxHeartbeats 4000000 in
/-- `csrr rd, mepc`. -/
theorem execSpec_csrr_mepc (cpu : CPU) (dq : DFrac) (c : MConf) (pc npc₀ : BitVec 64) (rd : BitVec 5)
    (hrd : rd ≠ 0#5) (v : BitVec 64) :
    execSpec (GF := GF) cpu dq c c
      (instruction.CSRReg (0x341#12, regidx.Regidx 0#5, regidx.Regidx rd, csrop.CSRRS)) pc npc₀ npc₀
      (gpr cpu rd (DFrac.own 1) v) (gpr cpu rd (DFrac.own 1) (c.mepc &&& 0xfffffffffffffffe#64)) := by
  intro Φ
  iintro ⟨HmConf, HPC, HnextPC, Hrd, HΦ⟩
  mconf_cases HmConf
  csrr_exec hrd
  simp only [update_bit0_eq]
  mconf_intro HmConf
  iapply HΦ $$ HmConf HPC HnextPC Hrd

/-- `csrr rd, mepc`. -/
theorem wp_m_csrr_mepc (cpu : CPU) (dq : DFrac) (c : MConf) (hok : MConf.ok (GF := GF) c) (pc : BitVec 64)
    (is_rvc : Bool) (rd : BitVec 5) (hrd : rd ≠ 0#5) (v : BitVec 64) :
    instr (GF := GF) pc is_rvc (instruction.CSRReg (0x341#12, regidx.Regidx 0#5, regidx.Regidx rd, csrop.CSRRS)) ∗
    mConf cpu dq c ∗ clockCells cpu ∗ pcIs cpu pc ∗ gpr cpu rd (DFrac.own 1) v ∗
    ▷ (mConf cpu dq c -∗ clockCells cpu -∗ pcIs cpu (pc + instrLen is_rvc) -∗
        gpr cpu rd (DFrac.own 1) (c.mepc &&& 0xfffffffffffffffe#64) -∗ wpLoop cpu)
    ⊢ wpLoop cpu :=
  wpLoop_m_instr cpu dq c c hok pc _ is_rvc _ _ _ (execSpec_csrr_mepc cpu dq c pc _ rd hrd v)

/-- `csrr rd, mepc`. -/
theorem wp_m_csrr_mepcPhys (cpu : CPU) (dq : DFrac) (c : MConf) (hok : MConf.ok (GF := GF) c) (pc : BitVec 64)
    (is_rvc : Bool) (rd : BitVec 5) (hrd : rd ≠ 0#5) (v : BitVec 64) :
    instrX (GF := GF) pc pc is_rvc (instruction.CSRReg (0x341#12, regidx.Regidx 0#5, regidx.Regidx rd, csrop.CSRRS)) ∗
    mConf cpu dq c ∗ clockCells cpu ∗ pcIs cpu pc ∗ gpr cpu rd (DFrac.own 1) v ∗
    ▷ (mConf cpu dq c -∗ clockCells cpu -∗ pcIs cpu (pc + instrLen is_rvc) -∗
        gpr cpu rd (DFrac.own 1) (c.mepc &&& 0xfffffffffffffffe#64) -∗ wpLoop cpu)
    ⊢ wpLoop cpu :=
  wpLoop_m_instrPhys cpu dq c .Machine (Or.inl rfl) c hok pc _ is_rvc _ _ _ (execSpec_csrr_mepc cpu dq c pc _ rd hrd v)

end MachCSL
