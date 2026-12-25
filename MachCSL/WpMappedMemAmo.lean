import MachCSL.WpMappedMemAmoPhys
import MachCSL.WpSmodeSatpU
import MachCSL.UMemAmoBase

/-! Acquire word AMOs on privately owned memory through a paged
supervisor mapping. The register operand may alias the destination. -/

namespace MachCSL

variable [platform : Board] [TorRam]

open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode Std
open Sail
open Sail.ArchSem (InstructionEffect)
open LeanRV64D LeanRV64D.Functions

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

theorem transSpecA.dataAmo {cpu : CPU} {c : MConf} {T : IProp GF} {va pa : BitVec 64}
    (h : transSpecA cpu c T va amoswapAq pa) (op : amoop) (aq rl : Bool) :
    transSpecA cpu c T va (MachCSL.dataAmo op aq rl) pa := by
  intro Φ
  rw [translateAddr_dataAmo]
  exact h Φ

/-- An acquire word AMO that unconditionally stores a new value.
The old word is sign extended into `rd`. -/
theorem execSpecF_amo_w_aqMapped {mode : PagingMode} [CurCtx] (cpu : CPU) (c : MConf)
    (sie : Bool) (root : BitVec 44) (hok : mode.SConfKpt (GF := GF) c root sie)
    (T : IProp GF) (htok : T ⊢ ctxTok cpu curCtx ∗ (ctxTok cpu curCtx -∗ T))
    (pc npc₀ : BitVec 64) (op : amoop) (hop : (op == .AMOCAS) = false)
    (rd rs1 rs2 : BitVec 5) (hrd : rd ≠ 0#5) (R : RegMap)
    (pa : BitVec 64) (old : BitVec 32)
    (hal : (RegMap.get R rs1).toNat % 4 = 0) (hram : inRam pa 4) (halp : pa.toNat % 4 = 0)
    (htr : transSpecA cpu c T (RegMap.get R rs1) amoswapAq pa) :
    execSpecPP (GF := GF) cpu (DFrac.own 1) .Supervisor c .Supervisor c
      (.AMO (op, true, false, .Regidx rs2, .Regidx rs1, 4, .Regidx rd)) pc npc₀ npc₀
      iprop(T ∗ gprFile cpu R ∗ bytesPointsTo pa 4 (DFrac.own 1) old)
      iprop(T ∗ gprFile cpu (R.set rd (BitVec.signExtend 64 old)) ∗
        bytesPointsTo pa 4 (DFrac.own 1) (umoNew op (BitVec.setWidth 32 (RegMap.get R rs2)) old)) := by
  have hva := is_aligned_vaddr_of (RegMap.get R rs1) 4 hal
  intro Φ
  iintro ⟨HmConf, HPC, HnextPC, ⟨HT, HF, Hbytes⟩, HΦ⟩
  conf_cases HmConf
  have hok' : SConfPhys (GF := GF) c sie := hok.phys
  obtain ⟨hpmp, hms, hpmm, hlpe⟩ := hok'
  obtain ⟨hSIE, hMPRV, hSXL, hMXR, hTSR, hTVM, hFS, hXS, hVS, hSD, hMPP⟩ := hms
  have hok' : SConfPhys (GF := GF) c sie := hok.phys
  have hpma := matching_pma_ram pa 4 hram (by decide) (by decide)
  have hclint := within_clint_ram pa 4 hram
  have halign := is_aligned_paddr_of pa 4 (by decide) halp
  have noFetch : (dataAmo op true false != .InstructionFetch ()) = true := rfl
  have noExec : (dataAmo op true false != .LoadExecute .Data) = true := rfl
  have noPteLoad : (dataAmo op true false != .Load .PageTableEntry) = true := rfl
  have noPteStore : (dataAmo op true false != .Store .PageTableEntry) = true := rfl
  unfold dataAmo at noFetch noExec noPteLoad noPteStore
  unfold execute
  swp_run 60
  iapply swp_bind
  iapply swp_rX_file
  iframe
  iintro HF
  swp_run 150
  iapply swp_bind
  conf_intro HmConf
  iapply (swp_transform_effective_address_S cpu (DFrac.own 1) c sie (.paged mode) root hok _ amoswapAq
    (by simp [kernelAccess]))
  iframe HmConf
  inext
  iintro HmConf
  conf_cases HmConf
  swp_run 100
  swp_triggers
  swp_run 100
  iapply swp_bind
  conf_intro HmConf
  iapply (htr.dataAmo op true false _)
  iframe HmConf HT
  iintro HmConf HT
  icases htok $$ HT with ⟨Htok, Hclose⟩
  conf_cases HmConf
  swp_run 40
  iapply swp_bind
  iapply swpKeep_swp
  iapply ((hpmp cpu (DFrac.own 1)).dataAmo op true false pa 4 _ (pmpOk_of_inRam hram))
  iframe
  inext
  iintro Hpmpcfg_n Hpmpaddr_n
  swp_run 100
  iapply swp_bind
  have hann := MachCSL.ArchSem.swp_announce (GF := GF) cpu
    (.AK_Write (.Write_RISCV_conditional, .Atomic (op, true, false, .Data, .Data))) pa 4
  unfold MachCSL.ArchSem.request at hann
  simp only [Sail.ArchSem.Mem_request.toArchSem]
  iapply hann
  inext
  swp_run 100
  iapply swp_bind
  conf_intro HmConf
  iapply (swp_checked_mem_read_amo4_S_ctx (hok := hok') (op := op) (w := old)
    (hram := hram) (hal := halp))
  iframe HmConf Htok Hbytes
  inext
  iintro HmConf Htok Hbytes
  conf_cases HmConf
  swp_run 60
  iapply swp_bind
  iapply swp_rX_file
  iframe
  iintro HF
  swp_run 100
  iapply swp_bind
  conf_intro HmConf
  iapply (swp_checked_mem_write_amo4_S_ctx (hok := hok') (op := op) (w := old)
    (hram := hram) (hal := halp))
  iframe HmConf Htok Hbytes
  inext
  iintro HmConf Htok Hbytes
  conf_cases HmConf
  swp_run 60
  iapply swp_bind
  iapply swp_wX_file (hrd := hrd)
  iframe
  inext
  iintro HF
  swp_run 10
  swp_triggers
  swp_run 10
  conf_intro HmConf
  iapply HΦ $$ HmConf HPC HnextPC [Hclose Htok HF Hbytes]
  iframe HF
  isplitl [Hclose Htok]
  · iapply Hclose $$ Htok
  cases op <;> simp only [umoNew] <;> iexact Hbytes

/-- The kernel's masked print lock uses `amoor.w.aq`. -/
theorem execSpecF_amoor_w_aqMapped {mode : PagingMode} [CurCtx] (cpu : CPU) (c : MConf)
    (sie : Bool) (root : BitVec 44) (hok : mode.SConfKpt (GF := GF) c root sie)
    (T : IProp GF) (htok : T ⊢ ctxTok cpu curCtx ∗ (ctxTok cpu curCtx -∗ T))
    (pc npc₀ : BitVec 64) (rd rs1 rs2 : BitVec 5) (hrd : rd ≠ 0#5) (R : RegMap)
    (pa : BitVec 64) (old : BitVec 32)
    (hal : (RegMap.get R rs1).toNat % 4 = 0) (hram : inRam pa 4) (halp : pa.toNat % 4 = 0)
    (htr : transSpecA cpu c T (RegMap.get R rs1) amoswapAq pa) :
    execSpecPP (GF := GF) cpu (DFrac.own 1) .Supervisor c .Supervisor c
      (.AMO (.AMOOR, true, false, .Regidx rs2, .Regidx rs1, 4, .Regidx rd)) pc npc₀ npc₀
      iprop(T ∗ gprFile cpu R ∗ bytesPointsTo pa 4 (DFrac.own 1) old)
      iprop(T ∗ gprFile cpu (R.set rd (BitVec.signExtend 64 old)) ∗
        bytesPointsTo pa 4 (DFrac.own 1) (BitVec.setWidth 32 (RegMap.get R rs2) ||| old)) :=
  execSpecF_amo_w_aqMapped cpu c sie root hok T htok pc npc₀ .AMOOR rfl rd rs1 rs2 hrd R
    pa old hal hram halp htr

end MachCSL
