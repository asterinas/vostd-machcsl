import MachCSL.WpBlockLRPhys
import MachCSL.WpSmodeSatpU
import MachCSL.WpSmodeMemPhys

/-! Word and doubleword LR.AQ and SC under paged supervisor translation. A failed SC
returns its nonzero status and the original bytes to the retry path. -/

namespace MachCSL

variable [platform : Board] [TorRam]

open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode Std
open Sail
open Sail.ArchSem (InstructionEffect)
open LeanRV64D LeanRV64D.Functions

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]

set_option maxHeartbeats 8500000
set_option maxRecDepth 100000

theorem transSpecA.of_same {cpu : CPU} {c : MConf} {T : IProp GF}
    {va pa : BitVec 64} {a b : MemoryAccessType mem_payload}
    (ht : transSpecA cpu c T va b pa) (h : SameTranslation a b) :
    transSpecA cpu c T va a pa := by
  intro Φ
  rw [h.address]
  exact ht Φ

theorem execSpecF_lr_aqMapped {mode : PagingMode} [CurCtx] (cpu : CPU) (c : MConf)
    (sie : Bool) (root : BitVec 44) (hok : mode.SConfKpt (GF := GF) c root sie)
    (T : IProp GF) (htok : T ⊢ ctxTok cpu curCtx ∗ (ctxTok cpu curCtx -∗ T))
    (pc npc₀ : BitVec 64)
    (rd rs1 : BitVec 5) (hrd : rd ≠ 0#5) (R : RegMap)
    (n : Nat) (width : n = 4 ∨ n = 8)
    (pa : BitVec 64) (old : BitVec (8 * n))
    (hal : (RegMap.get R rs1).toNat % n = 0) (hram : inRam pa n) (halp : pa.toNat % n = 0)
    (htr : transSpecA cpu c T (RegMap.get R rs1) (.Load .Data) pa) :
    execSpecPP (GF := GF) cpu (DFrac.own 1) .Supervisor c .Supervisor c
      (.LOADRES (true, false, .Regidx rs1, n, .Regidx rd)) pc npc₀ npc₀
      iprop(T ∗ gprFile cpu R ∗ bytesPointsTo pa n (DFrac.own 1) old)
      iprop(T ∗ gprFile cpu (R.set rd (BitVec.signExtend 64 old)) ∗
        bytesPointsTo pa n (DFrac.own 1) old) := by
  let sz := n
  have hw := width
  rcases width with rfl | rfl
  case' inl => have hsplit := split_on_page_boundary_4 (RegMap.get R rs1) hal
  case' inr => have hsplit := split_on_page_boundary_8 (RegMap.get R rs1) hal
  all_goals
    intro Φ
    iintro ⟨HmConf, HPC, HnextPC, ⟨HT, HF, Hbytes⟩, HΦ⟩
    have hva := is_aligned_vaddr_of (RegMap.get R rs1) sz hal
    have hok' : SConfPhys (GF := GF) c sie := hok.phys
    obtain ⟨hpmp, hms, hpmm, hlpe⟩ := hok'
    obtain ⟨hSIE, hMPRV, hSXL, hMXR, hTSR, hTVM, hFS, hXS, hVS, hSD, hMPP⟩ := hms
    have hok' : SConfPhys (GF := GF) c sie := hok.phys
    dsimp only [sz] at hva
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
    iapply (htr.of_same (sameTranslationLR true false) _)
    iframe HmConf HT
    iintro HmConf HT
    icases htok $$ HT with ⟨Htok, Hclose⟩
    conf_cases HmConf
    swp_run 40
    conf_intro HmConf
    iapply swp_bind
    iapply (swp_checked_mem_read_lr_S_ctx (n := sz) (width := hw) (hok := hok') (hram := hram) (hal := halp))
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
    iapply Hclose $$ Htok

theorem execSpecF_lr_w_aqMapped {mode : PagingMode} [CurCtx] (cpu : CPU) (c : MConf)
    (sie : Bool) (root : BitVec 44) (hok : mode.SConfKpt (GF := GF) c root sie)
    (T : IProp GF) (htok : T ⊢ ctxTok cpu curCtx ∗ (ctxTok cpu curCtx -∗ T))
    (pc npc₀ : BitVec 64)
    (rd rs1 : BitVec 5) (hrd : rd ≠ 0#5) (R : RegMap)
    (pa : BitVec 64) (old : BitVec 32)
    (hal : (RegMap.get R rs1).toNat % 4 = 0) (hram : inRam pa 4) (halp : pa.toNat % 4 = 0)
    (htr : transSpecA cpu c T (RegMap.get R rs1) (.Load .Data) pa) :
    execSpecPP (GF := GF) cpu (DFrac.own 1) .Supervisor c .Supervisor c
      (.LOADRES (true, false, .Regidx rs1, 4, .Regidx rd)) pc npc₀ npc₀
      iprop(T ∗ gprFile cpu R ∗ bytesPointsTo pa 4 (DFrac.own 1) old)
      iprop(T ∗ gprFile cpu (R.set rd (BitVec.signExtend 64 old)) ∗
        bytesPointsTo pa 4 (DFrac.own 1) old) :=
  execSpecF_lr_aqMapped cpu c sie root hok T htok pc npc₀ rd rs1 hrd R 4 (.inl rfl) pa old hal hram halp htr

theorem execSpecF_scMapped {mode : PagingMode} [CurCtx] (cpu : CPU) (c : MConf)
    (sie : Bool) (root : BitVec 44) (hok : mode.SConfKpt (GF := GF) c root sie)
    (T : IProp GF) (htok : T ⊢ ctxTok cpu curCtx ∗ (ctxTok cpu curCtx -∗ T))
    (pc npc₀ : BitVec 64)
    (rd rs1 rs2 : BitVec 5) (hrd : rd ≠ 0#5) (R : RegMap)
    (n : Nat) (width : n = 4 ∨ n = 8)
    (pa : BitVec 64) (old : BitVec (8 * n))
    (hal : (RegMap.get R rs1).toNat % n = 0) (hram : inRam pa n) (halp : pa.toNat % n = 0)
    (htr : transSpecA cpu c T (RegMap.get R rs1) (.Store .Data) pa) :
    execSpecPP (GF := GF) cpu (DFrac.own 1) .Supervisor c .Supervisor c
      (.STORECON (false, false, .Regidx rs2, .Regidx rs1, n, .Regidx rd)) pc npc₀ npc₀
      iprop(T ∗ gprFile cpu R ∗ bytesPointsTo pa n (DFrac.own 1) old)
      iprop(T ∗ ∃ ok : Bool, gprFile cpu (R.set rd (if ok then 0 else 1)) ∗
        bytesPointsTo pa n (DFrac.own 1) (if ok then BitVec.extractLsb' 0 (8 * n) (R.get rs2) else old)) := by
  let sz := n
  have hw := width
  rcases width with rfl | rfl
  case' inl => have hsplit := split_on_page_boundary_4 (RegMap.get R rs1) hal
  case' inr => have hsplit := split_on_page_boundary_8 (RegMap.get R rs1) hal
  all_goals
    intro Φ
    iintro ⟨HmConf, HPC, HnextPC, ⟨HT, HF, Hbytes⟩, HΦ⟩
    have hva := is_aligned_vaddr_of (RegMap.get R rs1) sz hal
    have hok' : SConfPhys (GF := GF) c sie := hok.phys
    obtain ⟨hpmp, hms, hpmm, hlpe⟩ := hok'
    obtain ⟨hSIE, hMPRV, hSXL, hMXR, hTSR, hTVM, hFS, hXS, hVS, hSD, hMPP⟩ := hms
    have hok' : SConfPhys (GF := GF) c sie := hok.phys
    have hpma := matching_pma_ram _ sz hram (by decide) (by decide)
    have hclint := within_clint_ram _ sz hram
    have halign := is_aligned_paddr_of _ sz (by decide) halp
    dsimp only [sz] at hva hpma hclint halign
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
    iapply (htr.of_same (sameTranslationSC false false) _)
    iframe HmConf HT
    iintro HmConf HT
    icases htok $$ HT with ⟨Htok, Hclose⟩
    conf_cases HmConf
    swp_run 40
    iapply swp_bind
    iapply swpKeep_swp
    iapply ((hpmp cpu (DFrac.own 1)).dataSC false false _ sz _ (pmpOk_of_inRam hram))
    iframe
    inext
    iintro Hpmpcfg_n Hpmpaddr_n
    swp_run 100
    iapply swp_bind
    have hann := MachCSL.ArchSem.swp_announce (GF := GF) cpu
      (.AK_Write (.Write_RISCV_conditional, .StoreConditional (false, false, .Data))) pa sz
    unfold MachCSL.ArchSem.request at hann
    simp only [Sail.ArchSem.Mem_request.toArchSem]
    iapply hann
    inext
    swp_run 100
    iapply swp_bind
    conf_intro HmConf
    iapply (swp_checked_mem_write_sc_S_ctx (n := sz) (width := hw) (hok := hok') (hram := hram) (hal := halp))
    iframe
    inext
    iintro %ok HmConf Htok Hbytes
    conf_cases HmConf
    swp_run 60
    iapply swp_bind
    iapply swp_wX_file (hrd := hrd)
    iframe
    inext
    iintro HF
    swp_run 30
    conf_intro HmConf
    iapply HΦ $$ HmConf HPC HnextPC [Hclose Htok HF Hbytes]
    isplitl [Hclose Htok]
    · iapply Hclose $$ Htok
    iexists ok
    have hr : BitVec.setWidth 64 (bool_bit_forwards (!ok)) = if ok then 0 else 1 := by
      cases ok <;> rfl
    rw [← hr]
    iframe HF Hbytes

theorem execSpecF_sc_wMapped {mode : PagingMode} [CurCtx] (cpu : CPU) (c : MConf)
    (sie : Bool) (root : BitVec 44) (hok : mode.SConfKpt (GF := GF) c root sie)
    (T : IProp GF) (htok : T ⊢ ctxTok cpu curCtx ∗ (ctxTok cpu curCtx -∗ T))
    (pc npc₀ : BitVec 64)
    (rd rs1 rs2 : BitVec 5) (hrd : rd ≠ 0#5) (R : RegMap)
    (pa : BitVec 64) (old : BitVec 32)
    (hal : (RegMap.get R rs1).toNat % 4 = 0) (hram : inRam pa 4) (halp : pa.toNat % 4 = 0)
    (htr : transSpecA cpu c T (RegMap.get R rs1) (.Store .Data) pa) :
    execSpecPP (GF := GF) cpu (DFrac.own 1) .Supervisor c .Supervisor c
      (.STORECON (false, false, .Regidx rs2, .Regidx rs1, 4, .Regidx rd)) pc npc₀ npc₀
      iprop(T ∗ gprFile cpu R ∗ bytesPointsTo pa 4 (DFrac.own 1) old)
      iprop(T ∗ ∃ ok : Bool, gprFile cpu (R.set rd (if ok then 0 else 1)) ∗
        bytesPointsTo pa 4 (DFrac.own 1) (if ok then BitVec.extractLsb' 0 32 (R.get rs2) else old)) :=
  execSpecF_scMapped cpu c sie root hok T htok pc npc₀ rd rs1 rs2 hrd R 4 (.inl rfl) pa old hal hram halp htr

end MachCSL
