import MachCSL.Reference
import MachCSL.WpMmodeCsr

/-! Execute the write to a direct-mode trap vector. The machine's
configured direct-mode alignment is four bytes. -/

namespace M0.Reset

open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode Std
open Sail Sail.ArchSem LeanRV64D LeanRV64D.Functions MachCSL

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

private theorem direct_legal (old vec : BitVec 64) (hd : BitVec.extractLsb' 0 2 vec = 0#2) :
    legalize_tvec old vec true 2 true 2 = pure vec := by
  have hm : _get_Mtvec_Mode vec = 0#2 := hd
  have hw : trapVectorMode_forwards 0#2 = .TV_Direct := rfl
  unfold legalize_tvec
  simp only [Mk_Mtvec, hm, hw, ↓reduceIte, pure_bind]
  rfl

private theorem direct_write (vec : BitVec 64) (hd : BitVec.extractLsb' 0 2 vec = 0#2) :
    set_mtvec vec = (do
      let _ ← readReg Register.mtvec
      writeReg Register.mtvec vec
      readReg Register.mtvec) := by
  unfold set_mtvec
  simp only [plat_mtvec_direct_mode_supported, plat_mtvec_vectored_mode_supported,
    plat_mtvec_direct_base_alignment_exp, plat_mtvec_vectored_base_alignment_exp,
    direct_legal _ vec hd, pure_bind]

variable [platform : Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]

private theorem write_mtvec (cpu : CPU) (old vec : BitVec 64)
    (hd : BitVec.extractLsb' 0 2 vec = 0#2)
    (Φ : Result (BitVec 64) Unit → IProp GF) :
    hwConfig cpu ∗ Register.mtvec ↦ᵣ[cpu] old ∗
    ▷ (Register.mtvec ↦ᵣ[cpu] vec -∗ Φ (.Ok vec))
    ⊢ swp cpu (write_CSR 0x305#12 vec) Φ := by
  iintro ⟨#Hhw, Hmtvec, HΦ⟩
  have hw : write_CSR 0x305#12 vec = (do pure (.Ok (← set_mtvec vec))) := rfl
  rw [hw, direct_write vec hd]
  swp_run 40
  iapply HΦ $$ Hmtvec

theorem execSpec_csrw_mtvec (cpu : CPU) (c : MConf) (pc npc : BitVec 64) (rs1 : BitVec 5)
    (hrs1 : rs1 ≠ 0#5) (old vec : BitVec 64) (hd : BitVec.extractLsb' 0 2 vec = 0#2) :
    execSpec (GF := GF) cpu (DFrac.own 1) c c
      (.CSRReg (0x305#12, .Regidx rs1, .Regidx 0#5, .CSRRW)) pc npc npc
      iprop(gpr cpu rs1 (DFrac.own 1) vec ∗ Register.mtvec ↦ᵣ[cpu] old)
      iprop(gpr cpu rs1 (DFrac.own 1) vec ∗ Register.mtvec ↦ᵣ[cpu] vec) := by
  intro Φ
  iintro ⟨HmConf, HPC, HnextPC, ⟨Hrs1, Hmtvec⟩, HΦ⟩
  mconf_cases HmConf
  unfold execute
  swp_run 30
  iapply swp_bind
  iapply swp_rX_bits (hrs := hrs1)
  iframe
  inext
  iintro Hrs1
  unfold doCSR
  generalize hW : write_CSR 0x305#12 = W
  swp_run 300
  subst hW
  iapply swp_bind
  iapply write_mtvec (hd := hd)
  iframe Hmtvec Hhw
  inext
  iintro Hmtvec
  swp_run 60
  try (unfold wX_bits wX; swp_run 40)
  ihave HmConf := confCells_intro cpu (DFrac.own 1) Privilege.Machine c
    $$ [Hcur_privilege Hhart_state Hmstatus Hmie Hmideleg Hmedeleg Hmepc Hsatp Hmenvcfg
        Hmcounteren Hmtimecmp Hstimecmp Hpmpcfg_n Hpmpaddr_n]
  · iframe
    iexact Hhw
  iapply HΦ $$ HmConf HPC HnextPC [Hrs1 Hmtvec]
  iframe Hrs1 Hmtvec

end M0.Reset
