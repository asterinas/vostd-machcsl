import MachCSL.WpMappedMemAmoPhys
import MachCSL.WpSmodeSatpU
import MachCSL.UMemAmoBase

/-! Word and doubleword AMOs on privately owned memory through a paged
supervisor mapping. The register operand may alias the destination, which can be x0. -/

namespace MachCSL

variable [platform : Board] [TorRam]

open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode Std
open Sail
open Sail.ArchSem (InstructionEffect)
open LeanRV64D LeanRV64D.Functions

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]

set_option maxHeartbeats 12000000
set_option maxRecDepth 100000

theorem transSpecA.dataAmo {cpu : CPU} {c : MConf} {T : IProp GF} {va pa : BitVec 64}
    (h : transSpecA cpu c T va amoswapAq pa) (op : amoop) (aq rl : Bool) :
    transSpecA cpu c T va (MachCSL.dataAmo op aq rl) pa := by
  intro Φ
  rw [translateAddr_dataAmo]
  exact h Φ

/-- Writing x0 consumes no register step. Use a continuation that does
not rely on a delay, for both x0 and ordinary destinations. -/
theorem swp_wX_discardable (cpu : CPU) (m : RegMap) (rd : BitVec 5) (w : BitVec 64)
    (Φ : Unit → IProp GF) :
    gprFile cpu m ∗ (gprFile cpu (if rd = 0#5 then m else m.set rd w) -∗ Φ ())
    ⊢ swp cpu (Functions.wX_bits (.Regidx rd) w) Φ := by
  iintro ⟨HF, HΦ⟩
  by_cases h0 : rd = 0#5
  · subst rd
    unfold Functions.wX_bits Functions.wX
    simp only [Sail.BitVec.toNatInt, Int.ofNat_eq_natCast, Int.toNat_natCast]
    swp_run 12
    iapply HΦ $$ HF
  rw [ite_eq_right h0]
  iapply swp_wX_file (hrd := h0)
  iframe

/-- An aligned word or doubleword AMO on owned RAM. Both relaxed and
acquire reads are supported. A nonzero destination takes the old value
sign extended to XLEN. A write to x0 leaves the register file unchanged. -/
theorem execSpecF_amoMapped {mode : PagingMode} [CurCtx] (cpu : CPU) (c : MConf)
    (sie : Bool) (root : BitVec 44) (hok : mode.SConfKpt (GF := GF) c root sie)
    (T : IProp GF) (htok : T ⊢ ctxTok cpu curCtx ∗ (ctxTok cpu curCtx -∗ T))
    (pc npc₀ : BitVec 64) (op : amoop) (hop : (op == .AMOCAS) = false)
    (aq : Bool) (rd rs1 rs2 : BitVec 5) (R : RegMap)
    (n : Nat) (width : n = 4 ∨ n = 8)
    (pa : BitVec 64) (old : BitVec (8 * n))
    (hal : (RegMap.get R rs1).toNat % n = 0) (hram : inRam pa n) (halp : pa.toNat % n = 0)
    (htr : transSpecA cpu c T (RegMap.get R rs1) amoswapAq pa) :
    execSpecPP (GF := GF) cpu (DFrac.own 1) .Supervisor c .Supervisor c
      (.AMO (op, aq, false, .Regidx rs2, .Regidx rs1, n, .Regidx rd)) pc npc₀ npc₀
      iprop(T ∗ gprFile cpu R ∗ bytesPointsTo pa n (DFrac.own 1) old)
      iprop(T ∗ gprFile cpu (if rd = 0#5 then R else R.set rd (BitVec.signExtend 64 old)) ∗
        bytesPointsTo pa n (DFrac.own 1) (umoNew op (BitVec.setWidth (8 * n) (RegMap.get R rs2)) old)) := by
  let sz := n
  let order := aq
  have hw := width
  rcases width with rfl | rfl <;> cases aq
  all_goals
    have hva := is_aligned_vaddr_of (RegMap.get R rs1) sz hal
    intro Φ
    iintro ⟨HmConf, HPC, HnextPC, ⟨HT, HF, Hbytes⟩, HΦ⟩
    conf_cases HmConf
    have hok' : SConfPhys (GF := GF) c sie := hok.phys
    obtain ⟨hpmp, hms, hpmm, hlpe⟩ := hok'
    obtain ⟨hSIE, hMPRV, hSXL, hMXR, hTSR, hTVM, hFS, hXS, hVS, hSD, hMPP⟩ := hms
    have hok' : SConfPhys (GF := GF) c sie := hok.phys
    have hpma := matching_pma_ram pa sz hram (by decide) (by decide)
    have hclint := within_clint_ram pa sz hram
    have halign := is_aligned_paddr_of pa sz (by decide) halp
    have noFetch : (dataAmo op order false != .InstructionFetch ()) = true := rfl
    have noExec : (dataAmo op order false != .LoadExecute .Data) = true := rfl
    have noPteLoad : (dataAmo op order false != .Load .PageTableEntry) = true := rfl
    have noPteStore : (dataAmo op order false != .Store .PageTableEntry) = true := rfl
    unfold dataAmo at noFetch noExec noPteLoad noPteStore
    dsimp only [sz] at hva hpma hclint halign
    dsimp only [order] at noFetch noExec noPteLoad noPteStore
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
    iapply (htr.dataAmo op order false _)
    iframe HmConf HT
    iintro HmConf HT
    icases htok $$ HT with ⟨Htok, Hclose⟩
    conf_cases HmConf
    swp_run 40
    iapply swp_bind
    iapply swpKeep_swp
    iapply ((hpmp cpu (DFrac.own 1)).dataAmo op order false pa sz _ (pmpOk_of_inRam hram))
    iframe
    inext
    iintro Hpmpcfg_n Hpmpaddr_n
    swp_run 100
    iapply swp_bind
    have hann := MachCSL.ArchSem.swp_announce (GF := GF) cpu
      (.AK_Write (.Write_RISCV_conditional, .Atomic (op, order, false, .Data, .Data))) pa sz
    unfold MachCSL.ArchSem.request at hann
    simp only [Sail.ArchSem.Mem_request.toArchSem]
    iapply hann
    inext
    swp_run 100
    iapply swp_bind
    conf_intro HmConf
    iapply (swp_checked_mem_read_amo_S_ctx (n := sz) (width := hw) (aq := order)
      (hok := hok') (op := op) (w := old)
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
    iapply (swp_checked_mem_write_amo_S_ctx (n := sz) (width := hw) (aq := order)
      (hok := hok') (op := op) (w := old)
      (hram := hram) (hal := halp))
    iframe HmConf Htok Hbytes
    inext
    iintro HmConf Htok Hbytes
    conf_cases HmConf
    swp_run 60
    iapply swp_bind
    iapply swp_wX_discardable
    iframe
    iintro HF
    swp_run 10
    swp_triggers
    swp_run 10
    conf_intro HmConf
    iapply HΦ $$ HmConf HPC HnextPC [Hclose Htok HF Hbytes]
    iframe HF
    isplitl [Hclose Htok]
    · iapply Hclose $$ Htok
    cases op <;> simp only [umoNew] <;> first
      | iexact Hbytes
      | rw [zopz0zI_s_eq]; iexact Hbytes
      | rw [zopz0zI_u_eq]; iexact Hbytes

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
  have h := execSpecF_amoMapped cpu c sie root hok T htok pc npc₀ op hop true rd rs1 rs2 R
    4 (.inl rfl) pa old hal hram halp htr
  rw [ite_eq_right hrd] at h
  exact h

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
