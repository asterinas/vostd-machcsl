import MachCSL.WpSmodeSatpU
import MachCSL.WpSmodeMemPhys

/-! Supervisor accesses through an abstract mapping that owns the
current context token. A translation may update the TLB. We borrow
the token from the *returned* mapping to perform the physical access
and use its closing wand to restore the mapping afterwards. -/

namespace MachCSL

variable [platform : Board] [TorRam]

open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode Std
open Sail
open Sail.ArchSem (InstructionEffect)
open LeanRV64D LeanRV64D.Functions

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]

set_option hygiene false in
macro "mapped_store_proof" lem:ident n:num spl:term:max : tactic =>
  `(tactic| (
    intro Φ
    iintro ⟨HmConf, HPC, HnextPC, ⟨HT, HF, Hbytes⟩, HΦ⟩
    have hva := is_aligned_vaddr_of (RegMap.get R rs1 + BitVec.signExtend 64 imm) $n hal
    have hsplit := $spl
    have hok' : SConfPhys (GF := GF) c sie := hok.phys
    obtain ⟨hpmp, hms, hpmm, hlpe⟩ := hok'
    obtain ⟨hSIE, hMPRV, hSXL, hMXR, hTSR, hTVM, hFS, hXS, hVS, hSD, hMPP⟩ := hms
    have hok' : SConfPhys (GF := GF) c sie := hok.phys
    have hpma := matching_pma_ram _ $n hram (by decide) (by decide)
    have hclint := within_clint_ram _ $n hram
    have halign := is_aligned_paddr_of _ $n (by decide) halp
    conf_cases HmConf
    unfold execute
    swp_run 60
    iapply swp_bind
    iapply swp_rX_file
    iframe
    iintro HF
    swp_run 60
    iapply swp_bind
    iapply swp_rX_file
    iframe
    iintro HF
    swp_run 150
    iapply swp_bind
    conf_intro HmConf
    iapply (swp_transform_effective_address_S cpu (DFrac.own 1) c sie (KTier.paged mode) root hok _ _
      (Or.inr (Or.inr (Or.inl rfl))))
    iframe HmConf
    inext
    iintro HmConf
    conf_cases HmConf
    swp_run 100
    swp_triggers
    simp only [hsplit]
    swp_run 100
    iapply swp_bind
    conf_intro HmConf
    iapply (swp_translationMode_tier cpu (DFrac.own 1) c sie (KTier.paged mode) root hok)
    iframe HmConf
    inext
    iintro HmConf
    conf_cases HmConf
    swp_run 100
    iapply swp_bind
    conf_intro HmConf
    iapply (swp_transform_effective_address_S cpu (DFrac.own 1) c sie (KTier.paged mode) root hok _ _ (Or.inr (Or.inr (Or.inl rfl))))
    iframe HmConf
    inext
    iintro HmConf
    conf_cases HmConf
    swp_run 100
    iapply swp_bind
    conf_intro HmConf
    iapply (htr _)
    iframe HmConf HT
    iintro HmConf HT
    icases htok $$ HT with ⟨Htok, Hclose⟩
    conf_cases HmConf
    swp_run 40
    iapply swp_bind
    iapply swpKeep_swp
    iapply (hpmp cpu (DFrac.own 1) _ $n _ _ (by simp [kernelAccess]) (pmpOk_of_inRam hram))
    iframe
    inext
    iintro Hpmpcfg_n Hpmpaddr_n
    swp_run 100
    iapply swp_bind
    have hann := MachCSL.ArchSem.swp_announce (GF := GF) cpu (.AK_Write (.Write_plain, .Store .Data)) pa $n
    unfold MachCSL.ArchSem.request at hann
    simp only [Sail.ArchSem.Mem_request.toArchSem]
    iapply hann
    inext
    swp_run 100
    iapply swp_bind
    conf_intro HmConf
    iapply ($lem:ident (hok := hok') (hram := hram) (hal := halp))
    iframe
    inext
    iintro HmConf Htok Hbytes
    conf_cases HmConf
    swp_run 30
    conf_intro HmConf
    iapply HΦ $$ HmConf HPC HnextPC [Hclose Htok HF Hbytes]
    iframe HF Hbytes
    iapply Hclose $$ Htok))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Supervisor `sb` through a translation that holds the context token. -/
theorem execSpecF_sbMapped {mode : PagingMode} [CurCtx] (cpu : CPU) (c : MConf) (sie : Bool) (root : BitVec 44)
    (hok : mode.SConfKpt (GF := GF) c root sie) (T : IProp GF)
    (htok : T ⊢ ctxTok cpu curCtx ∗ (ctxTok cpu curCtx -∗ T))
    (pc npc₀ : BitVec 64) (imm : BitVec 12) (rs1 rs2 : BitVec 5) (R : RegMap)
    (pa : BitVec 64) (old : BitVec 8)
    (hram : inRam pa 1)
    (htr : transSpecA cpu c T (RegMap.get R rs1 + BitVec.signExtend 64 imm)
      (MemoryAccessType.Store mem_payload.Data) pa) :
    execSpecPP (GF := GF) cpu (DFrac.own 1) Privilege.Supervisor c Privilege.Supervisor c
      (instruction.STORE (imm, regidx.Regidx rs2, regidx.Regidx rs1, 1)) pc npc₀ npc₀
      iprop(T ∗ gprFile cpu R ∗ bytesPointsTo pa 1 (DFrac.own 1) old)
      iprop(T ∗ gprFile cpu R ∗ bytesPointsTo pa 1 (DFrac.own 1) (BitVec.extractLsb' 0 8 (RegMap.get R rs2))) := by
  have hal : (RegMap.get R rs1 + BitVec.signExtend 64 imm).toNat % 1 = 0 := Nat.mod_one _
  have halp : pa.toNat % 1 = 0 := Nat.mod_one _
  mapped_store_proof swp_checked_mem_write_store1_S 1
    (split_on_page_boundary_1 (RegMap.get R rs1 + BitVec.signExtend 64 imm))

end MachCSL
