import MachCSL.WpMappedMem

namespace MachCSL

variable [platform : Board] [TorRam]

open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode Std
open Sail
open Sail.ArchSem (InstructionEffect)
open LeanRV64D LeanRV64D.Functions

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]

set_option hygiene false in
macro "mapped_load_proof" lem:ident n:num spl:term:max : tactic =>
  `(tactic| (
    intro Φ
    iintro ⟨HmConf, HPC, HnextPC, ⟨HT, HF, Hbytes⟩, HΦ⟩
    have hva := is_aligned_vaddr_of (RegMap.get R rs1 + BitVec.signExtend 64 imm) $n hal
    have hsplit := $spl
    have hok' : SConfPhys (GF := GF) c sie := hok.phys
    obtain ⟨hpmp, hms, hpmm, hlpe⟩ := hok'
    obtain ⟨hSIE, hMPRV, hSXL, hMXR, hTSR, hTVM, hFS, hXS, hVS, hSD, hMPP⟩ := hms
    have hok' : SConfPhys (GF := GF) c sie := hok.phys
    conf_cases HmConf
    unfold execute
    swp_run 60
    iapply swp_bind
    iapply swp_rX_file
    iframe
    iintro HF
    swp_run 150
    iapply swp_bind
    conf_intro HmConf
    iapply (swp_transform_effective_address_S cpu (DFrac.own 1) c sie (KTier.paged mode) root hok _ _ (Or.inr (Or.inl rfl)))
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
    iapply (swp_transform_effective_address_S cpu (DFrac.own 1) c sie (KTier.paged mode) root hok _ _ (Or.inr (Or.inl rfl)))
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
    conf_intro HmConf
    iapply swp_bind
    iapply ($lem:ident (hok := hok') (hram := hram) (hal := halp))
    iframe
    inext
    iintro HmConf Htok Hbytes
    conf_cases HmConf
    swp_run 60
    swp_triggers
    swp_run 60
    iapply swp_bind
    iapply swp_wX_file (hrd := hrd)
    iframe
    inext
    iintro HF
    swp_run 10
    conf_intro HmConf
    iapply HΦ $$ HmConf HPC HnextPC [Hclose Htok HF Hbytes]
    iframe HF Hbytes
    iapply Hclose $$ Htok))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Supervisor `sd` through a translation that holds the context token. -/
theorem execSpecF_sdMapped {mode : PagingMode} [CurCtx] (cpu : CPU) (c : MConf) (sie : Bool) (root : BitVec 44)
    (hok : mode.SConfKpt (GF := GF) c root sie) (T : IProp GF)
    (htok : T ⊢ ctxTok cpu curCtx ∗ (ctxTok cpu curCtx -∗ T))
    (pc npc₀ : BitVec 64) (imm : BitVec 12) (rs1 rs2 : BitVec 5) (R : RegMap)
    (pa : BitVec 64) (old : BitVec 64)
    (hal : (RegMap.get R rs1 + BitVec.signExtend 64 imm).toNat % 8 = 0) (hram : inRam pa 8) (halp : pa.toNat % 8 = 0)
    (htr : transSpecA cpu c T (RegMap.get R rs1 + BitVec.signExtend 64 imm)
      (MemoryAccessType.Store mem_payload.Data) pa) :
    execSpecPP (GF := GF) cpu (DFrac.own 1) Privilege.Supervisor c Privilege.Supervisor c
      (instruction.STORE (imm, regidx.Regidx rs2, regidx.Regidx rs1, 8)) pc npc₀ npc₀
      iprop(T ∗ gprFile cpu R ∗ bytesPointsTo pa 8 (DFrac.own 1) old)
      iprop(T ∗ gprFile cpu R ∗ bytesPointsTo pa 8 (DFrac.own 1) (RegMap.get R rs2)) := by
  mapped_store_proof swp_checked_mem_write_store8_S 8
    (split_on_page_boundary_8 (RegMap.get R rs1 + BitVec.signExtend 64 imm) hal)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Supervisor `ld` through a translation that holds the context token. -/
theorem execSpecF_ldMapped {mode : PagingMode} [CurCtx] (cpu : CPU) (c : MConf) (sie : Bool) (root : BitVec 44)
    (hok : mode.SConfKpt (GF := GF) c root sie) (T : IProp GF)
    (htok : T ⊢ ctxTok cpu curCtx ∗ (ctxTok cpu curCtx -∗ T))
    (pc npc₀ : BitVec 64) (imm : BitVec 12) (rd rs1 : BitVec 5) (hrd : rd ≠ 0#5) (R : RegMap)
    (pa : BitVec 64) (dq' : DFrac) (v : BitVec 64)
    (hal : (RegMap.get R rs1 + BitVec.signExtend 64 imm).toNat % 8 = 0) (hram : inRam pa 8) (halp : pa.toNat % 8 = 0)
    (htr : transSpecA cpu c T (RegMap.get R rs1 + BitVec.signExtend 64 imm)
      (MemoryAccessType.Load mem_payload.Data) pa) :
    execSpecPP (GF := GF) cpu (DFrac.own 1) Privilege.Supervisor c Privilege.Supervisor c
      (instruction.LOAD (imm, regidx.Regidx rs1, regidx.Regidx rd, false, 8)) pc npc₀ npc₀
      iprop(T ∗ gprFile cpu R ∗ bytesPointsTo pa 8 dq' v)
      iprop(T ∗ gprFile cpu (RegMap.set R rd v) ∗ bytesPointsTo pa 8 dq' v) := by
  mapped_load_proof swp_checked_mem_read_load8_S 8
    (split_on_page_boundary_8 (RegMap.get R rs1 + BitVec.signExtend 64 imm) hal)

end MachCSL
