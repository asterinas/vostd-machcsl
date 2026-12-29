import MachCSL.WpMappedMemAmoAccess
import MachCSL.WpExclCtx

/-! Supervisor AMO halves over RAM owned by the current context.
The read takes a reservation at the head of the word history. The
matching exclusive write updates the owned bytes and clears it. -/

namespace MachCSL

variable [platform : Board] [TorRam]

open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode Std
open Sail
open Sail.ArchSem (InstructionEffect)
open LeanRV64D LeanRV64D.Functions

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]

/-- The existing kernel PMP assumption suffices for every data AMO. -/
theorem pmpPassesS.dataAmo {cpu : CPU} {dq : DFrac} {c : MConf}
    (h : pmpPassesS (GF := GF) cpu dq c) (op : amoop) (aq rl : Bool)
    (pa : BitVec 64) (width : Nat) (Φ : Option ExceptionType → IProp GF) (hp : pmpOk pa width) :
    Register.pmpcfg_n ↦ᵣ[cpu]{dq} c.pmpcfg ∗ Register.pmpaddr_n ↦ᵣ[cpu]{dq} c.pmpaddr ∗
    ▷ (Register.pmpcfg_n ↦ᵣ[cpu]{dq} c.pmpcfg -∗ Register.pmpaddr_n ↦ᵣ[cpu]{dq} c.pmpaddr -∗ Φ none)
    ⊢ swpKeep cpu (pmpCheck (.Physaddr pa) width (MachCSL.dataAmo op aq rl) .Supervisor) Φ := by
  rw [pmpCheck_dataAmo]
  exact h pa width amoswapAq Φ (by simp [kernelAccess]) hp

set_option hygiene false in
macro "checked_amo_prefix" : tactic =>
  `(tactic| (
    conf_cases HmConf
    obtain ⟨hpmp, hms, hpmm, hlpe⟩ := hok
    obtain ⟨hSIE, hMPRV, hSXL, hMXR, hTSR, hTVM, hFS, hXS, hVS, hSD, hMPP⟩ := hms
    have hpma := matching_pma_ram pa sz hram (by decide) (by decide)
    have hclint := within_clint_ram pa sz hram
    have halign := is_aligned_paddr_of pa sz (by decide) hal
    dsimp only [sz] at hpma hclint halign
    swp_run 60
    iapply swp_bind
    iapply swpKeep_swp
    iapply ((hpmp cpu dq).dataAmo op order false pa sz _ (pmpOk_of_inRam hram))
    iframe
    inext
    iintro Hpmpcfg_n Hpmpaddr_n
    swp_run 80))

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option swp_run.memStop true

theorem swp_checked_mem_read_amo_S_ctx [CurCtx] (cpu : CPU) (dq : DFrac) (c : MConf)
    (sie : Bool) (hok : SConfPhys (GF := GF) c sie) (op : amoop) (aq : Bool)
    (n : Nat) (width : n = 4 ∨ n = 8)
    (pa : BitVec 64) (w : BitVec (8 * n)) (hram : inRam pa n) (hal : pa.toNat % n = 0)
    (Φ : Result ((BitVec (8 * n)) × Unit) (physaddr × ExceptionType) → IProp GF) :
    confCells cpu dq .Supervisor c ∗ ctxTok cpu curCtx ∗ bytesPointsTo pa n (DFrac.own 1) w ∗
    ▷ (confCells cpu dq .Supervisor c -∗ ctxTok cpu curCtx -∗ bytesPointsTo pa n (DFrac.own 1) w -∗
        Φ (.Ok (w, ())))
    ⊢ swp cpu (checked_mem_read (dataAmo op aq false) .PBMT_PMA
        .Supervisor (.Physaddr pa) n aq false true false) Φ := by
  let sz := n
  let order := aq
  rcases width with rfl | rfl <;> cases aq
  all_goals
    iintro ⟨HmConf, Htok, Hbytes, HΦ⟩
    unfold checked_mem_read
    checked_amo_prefix
    iapply swp_bind
    icases ctxTok_cases cpu curCtx $$ Htok with ⟨Hctx, %r, Hfrag⟩
    iapply (swp_sail_mem_read_excl_au cpu _ _ _ order rfl rfl (by decide) r)
    iframe Hfrag
    ihave Hau := ctxBytes_exclReadAU curCtx pa sz (DFrac.own 1) w $$ Hbytes
    iapply exclReadAU_wand pa sz _ _ $$ Hau
    inext
    iintro %w1 ⟨%hw1, Hbytes⟩ Hfrag
    subst w1
    ihave Htok := ctxTok_introB cpu curCtx _ _ $$ [Hctx Hfrag]
    · iframe Hctx Hfrag
    swp_run 60
    conf_intro HmConf
    iapply HΦ $$ HmConf Htok Hbytes

theorem swp_checked_mem_read_amo4_S_ctx [CurCtx] (cpu : CPU) (dq : DFrac) (c : MConf)
    (sie : Bool) (hok : SConfPhys (GF := GF) c sie) (op : amoop)
    (pa : BitVec 64) (w : BitVec 32) (hram : inRam pa 4) (hal : pa.toNat % 4 = 0)
    (Φ : Result ((BitVec (8 * 4)) × Unit) (physaddr × ExceptionType) → IProp GF) :
    confCells cpu dq .Supervisor c ∗ ctxTok cpu curCtx ∗ bytesPointsTo pa 4 (DFrac.own 1) w ∗
    ▷ (confCells cpu dq .Supervisor c -∗ ctxTok cpu curCtx -∗ bytesPointsTo pa 4 (DFrac.own 1) w -∗
        Φ (.Ok (w, ())))
    ⊢ swp cpu (checked_mem_read (dataAmo op true false) .PBMT_PMA
        .Supervisor (.Physaddr pa) 4 true false true false) Φ :=
  swp_checked_mem_read_amo_S_ctx cpu dq c sie hok op true 4 (.inl rfl) pa w hram hal Φ

theorem swp_checked_mem_write_amo_S_ctx [CurCtx] (cpu : CPU) (dq : DFrac) (c : MConf)
    (sie : Bool) (hok : SConfPhys (GF := GF) c sie) (op : amoop) (aq : Bool)
    (n : Nat) (width : n = 4 ∨ n = 8)
    (pa : BitVec 64) (w data : BitVec (8 * n)) (hram : inRam pa n) (hal : pa.toNat % n = 0)
    (Φ : Result Bool (physaddr × ExceptionType) → IProp GF) :
    confCells cpu dq .Supervisor c ∗ ctxTok cpu curCtx ∗ bytesPointsTo pa n (DFrac.own 1) w ∗
    ▷ (confCells cpu dq .Supervisor c -∗ ctxTok cpu curCtx -∗ bytesPointsTo pa n (DFrac.own 1) data -∗
        Φ (.Ok true))
    ⊢ swp cpu (checked_mem_write (.Physaddr pa) n data (dataAmo op aq false) .PBMT_PMA
        .Supervisor () false false true) Φ := by
  let sz := n
  let order := aq
  rcases width with rfl | rfl <;> cases aq
  all_goals
    iintro ⟨HmConf, Htok, Hbytes, HΦ⟩
    unfold checked_mem_write
    checked_amo_prefix
    iapply swp_bind
    icases ctxTok_cases cpu curCtx $$ Htok with ⟨Hctx, %r, Hfrag⟩
    iapply (swp_sail_mem_write_excl_ctx cpu _ pa sz curCtx r w data rfl rfl)
    iframe Hctx Hfrag Hbytes
    inext
    iintro Hctx Hfrag Hbytes
    ihave Htok := ctxTok_introB cpu curCtx none false $$ [Hctx Hfrag]
    · iframe Hctx Hfrag
    swp_run 60
    conf_intro HmConf
    iapply HΦ $$ HmConf Htok Hbytes

theorem swp_checked_mem_write_amo4_S_ctx [CurCtx] (cpu : CPU) (dq : DFrac) (c : MConf)
    (sie : Bool) (hok : SConfPhys (GF := GF) c sie) (op : amoop)
    (pa : BitVec 64) (w data : BitVec 32) (hram : inRam pa 4) (hal : pa.toNat % 4 = 0)
    (Φ : Result Bool (physaddr × ExceptionType) → IProp GF) :
    confCells cpu dq .Supervisor c ∗ ctxTok cpu curCtx ∗ bytesPointsTo pa 4 (DFrac.own 1) w ∗
    ▷ (confCells cpu dq .Supervisor c -∗ ctxTok cpu curCtx -∗ bytesPointsTo pa 4 (DFrac.own 1) data -∗
        Φ (.Ok true))
    ⊢ swp cpu (checked_mem_write (.Physaddr pa) 4 data (dataAmo op true false) .PBMT_PMA
        .Supervisor () false false true) Φ :=
  swp_checked_mem_write_amo_S_ctx cpu dq c sie hok op true 4 (.inl rfl) pa w data hram hal Φ

end MachCSL
