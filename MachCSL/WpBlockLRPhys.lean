import MachCSL.WpBlockLRAccess
import MachCSL.WpExclCtx

/-! Supervisor LR.W.AQ and SC.W over owned RAM. The reservation
is kept in the context, and either response from the model's SC
check is passed to the continuation. -/

namespace MachCSL

open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode Std
open Sail
open Sail.ArchSem (InstructionEffect)
open LeanRV64D LeanRV64D.Functions

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]

theorem pmpPassesS.dataLR {cpu : CPU} {dq : DFrac} {c : MConf}
    (h : pmpPassesS (GF := GF) cpu dq c) (aq rl : Bool)
    (pa : BitVec 64) (width : Nat) (Φ : Option ExceptionType → IProp GF) (hp : pmpOk pa width) :
    Register.pmpcfg_n ↦ᵣ[cpu]{dq} c.pmpcfg ∗ Register.pmpaddr_n ↦ᵣ[cpu]{dq} c.pmpaddr ∗
    ▷ (Register.pmpcfg_n ↦ᵣ[cpu]{dq} c.pmpcfg -∗ Register.pmpaddr_n ↦ᵣ[cpu]{dq} c.pmpaddr -∗ Φ none)
    ⊢ swpKeep cpu (pmpCheck (.Physaddr pa) width (MachCSL.dataLR aq rl) .Supervisor) Φ := by
  rw [pmpCheck_dataLR]
  exact h pa width (.Load .Data) Φ (by simp [kernelAccess]) hp

theorem pmpPassesS.dataSC {cpu : CPU} {dq : DFrac} {c : MConf}
    (h : pmpPassesS (GF := GF) cpu dq c) (aq rl : Bool)
    (pa : BitVec 64) (width : Nat) (Φ : Option ExceptionType → IProp GF) (hp : pmpOk pa width) :
    Register.pmpcfg_n ↦ᵣ[cpu]{dq} c.pmpcfg ∗ Register.pmpaddr_n ↦ᵣ[cpu]{dq} c.pmpaddr ∗
    ▷ (Register.pmpcfg_n ↦ᵣ[cpu]{dq} c.pmpcfg -∗ Register.pmpaddr_n ↦ᵣ[cpu]{dq} c.pmpaddr -∗ Φ none)
    ⊢ swpKeep cpu (pmpCheck (.Physaddr pa) width (MachCSL.dataSC aq rl) .Supervisor) Φ := by
  rw [pmpCheck_dataSC]
  exact h pa width (.Store .Data) Φ (by simp [kernelAccess]) hp

set_option hygiene false in
macro "checked_lrsc_prefix" hp:term:max : tactic =>
  `(tactic| (
    conf_cases HmConf
    obtain ⟨hpmp, hms, hpmm, hlpe⟩ := hok
    obtain ⟨hSIE, hMPRV, hSXL, hMXR, hTSR, hTVM, hFS, hXS, hVS, hSD, hMPP⟩ := hms
    have hpma := matching_pma_ram pa 4 hram (by decide) (by decide)
    have hclint := within_clint_ram pa 4 hram
    have halign := is_aligned_paddr_of pa 4 (by decide) hal
    swp_run 60
    iapply swp_bind
    iapply swpKeep_swp
    iapply ($hp (hpmp cpu dq) pa 4 _ (pmpOk_of_inRam hram))
    iframe
    inext
    iintro Hpmpcfg_n Hpmpaddr_n
    swp_run 80))

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option swp_run.memStop true

theorem swp_checked_mem_read_lr4_S_ctx [CurCtx] (cpu : CPU) (dq : DFrac) (c : MConf)
    (sie : Bool) (hok : SConfPhys (GF := GF) c sie)
    (pa : BitVec 64) (w : BitVec 32) (hram : inRam pa 4) (hal : pa.toNat % 4 = 0)
    (Φ : Result ((BitVec (8 * 4)) × Unit) (physaddr × ExceptionType) → IProp GF) :
    confCells cpu dq .Supervisor c ∗ ctxTok cpu curCtx ∗ bytesPointsTo pa 4 (DFrac.own 1) w ∗
    ▷ (confCells cpu dq .Supervisor c -∗ ctxTok cpu curCtx -∗ bytesPointsTo pa 4 (DFrac.own 1) w -∗
        Φ (.Ok (w, ())))
    ⊢ swp cpu (checked_mem_read (dataLR true false) .PBMT_PMA
        .Supervisor (.Physaddr pa) 4 true false true false) Φ := by
  iintro ⟨HmConf, Htok, Hbytes, HΦ⟩
  unfold checked_mem_read
  checked_lrsc_prefix (fun h => pmpPassesS.dataLR h true false)
  iapply swp_bind
  icases ctxTok_cases cpu curCtx $$ Htok with ⟨Hctx, %r, Hfrag⟩
  iapply (swp_sail_mem_read_excl_au cpu _ _ _ true rfl rfl (by decide) r)
  iframe Hfrag
  ihave Hau := ctxBytes_exclReadAU curCtx pa 4 (DFrac.own 1) w $$ Hbytes
  iapply exclReadAU_wand pa 4 _ _ $$ Hau
  inext
  iintro %w1 ⟨%hw1, Hbytes⟩ Hfrag
  subst w1
  ihave Htok := ctxTok_introB cpu curCtx _ _ $$ [Hctx Hfrag]
  · iframe Hctx Hfrag
  swp_run 60
  conf_intro HmConf
  iapply HΦ $$ HmConf Htok Hbytes

theorem swp_checked_mem_write_sc4_S_ctx [CurCtx] (cpu : CPU) (dq : DFrac) (c : MConf)
    (sie : Bool) (hok : SConfPhys (GF := GF) c sie)
    (pa : BitVec 64) (w data : BitVec 32) (hram : inRam pa 4) (hal : pa.toNat % 4 = 0)
    (Φ : Result Bool (physaddr × ExceptionType) → IProp GF) :
    confCells cpu dq .Supervisor c ∗ ctxTok cpu curCtx ∗ bytesPointsTo pa 4 (DFrac.own 1) w ∗
    ▷ (∀ ok : Bool, confCells cpu dq .Supervisor c -∗ ctxTok cpu curCtx -∗ bytesPointsTo pa 4 (DFrac.own 1) (if ok then data else w) -∗
        Φ (.Ok ok))
    ⊢ swp cpu (checked_mem_write (.Physaddr pa) 4 data (dataSC false false) .PBMT_PMA
        .Supervisor () false false true) Φ := by
  iintro ⟨HmConf, Htok, Hbytes, HΦ⟩
  unfold checked_mem_write
  checked_lrsc_prefix (fun h => pmpPassesS.dataSC h false false)
  iapply swp_bind
  icases ctxTok_cases cpu curCtx $$ Htok with ⟨Hctx, %r, Hfrag⟩
  iapply (swp_sail_mem_sc_ctx cpu _ pa 4 curCtx r w data rfl rfl)
  iframe Hctx Hfrag Hbytes
  inext
  iintro %ok Hctx ⟨%r', Hfrag⟩ Hbytes
  ihave Htok := ctxTok_intro cpu curCtx r' $$ [Hctx Hfrag]
  · iframe Hctx Hfrag
  ispecialize HΦ $$ %ok
  cases ok <;> swp_run 60
  all_goals
    conf_intro HmConf
    iapply HΦ $$ HmConf Htok Hbytes

end MachCSL
