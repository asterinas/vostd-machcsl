import MachCSL.Supervisor.BootFetch.Leaf

/-! A supervisor access can follow pointer PTEs with software bits
and terminate at a global 4 KiB image page. -/
namespace MachCSL.BootFetch
open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode Std
open Sail LeanRV64D LeanRV64D.Functions

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def output (m : PagingMode) (ppn : BitVec 44) (a d : BitVec 1) (addr : BitVec 64) :
    PTW_Output m.width :=
  { m.kptWalkOut ppn (word ppn a d) addr with global := true }

variable [Board] [TorRam] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
variable [CurCtx]

theorem walk (kind : Operation) (m : PagingMode) (cpu : CPU) (dq : DFrac)
    (c : MConf) (sie : Bool) (hok : SConfPhys (GF := GF) c sie)
    (path : OwnedPath) (vpn : BitVec m.vpnBits) (level : Nat) (ok : path.valid vpn level)
    (mxr do_sum : Bool) (ppn : BitVec 44) (a d : BitVec 1)
    (Φ : Result (PTW_Output m.width × Unit) (PTW_Error × Unit) → IProp GF) :
    confCells cpu dq .Supervisor c ∗ ctxTok cpu curCtx ∗ path.ptrs vpn level ∗
    bytesPointsTo (path.addr vpn 0) 8 (.own 1) (word ppn a d) ∗
    ▷ (confCells cpu dq .Supervisor c -∗ ctxTok cpu curCtx -∗ path.ptrs vpn level -∗
        bytesPointsTo (path.addr vpn 0) 8 (.own 1) (word ppn a d) -∗
        Φ (.Ok (output m ppn a d (path.addr vpn 0),())))
    ⊢ swp cpu (m.pt_walk vpn kind.access .Supervisor mxr do_sum (path.base level) level false ()) Φ := by
  induction level with
  | succ j ih =>
    simp only [OwnedPath.ptrs]
    iintro ⟨Hc,Htok,⟨Hptr,Hpath⟩,Hleaf,HΦ⟩
    iapply m.swp_pt_walk_ptr_own cpu dq c sie hok (path.base (j+1)) (path.base j) vpn j
      kind.access mxr do_sum () (path.frac (j+1)) (path.rsw (j+1)) (ok _ (Nat.le_refl _))
    iframe Hc Htok Hptr
    inext
    iintro Hc Htok Hptr
    iapply ih (fun k hk => ok k (Nat.le_succ_of_le hk))
    iframe Hc Htok Hpath Hleaf
    inext
    iintro Hc Htok Hpath Hleaf
    iapply HΦ $$ Hc Htok [Hptr Hpath] Hleaf
    iframe Hptr Hpath
  | zero =>
    have addr := ok 0 (Nat.le_refl _)
    iintro ⟨Hc,Htok,Hpath,Hleaf,HΦ⟩
    unfold PagingMode.pt_walk
    erw [Functions.pt_walk]
    cases m
    all_goals
      simp only [PagingMode.width,Nat.reduceAdd,Functions.pagesize_bits,translate_PTE_addr]
      reduce_closed_widths
      swp_run 40
      reduce_closed_widths
      erw [pteAddr_add (path.base 0) (vpnIdx vpn 0)]
      iapply swp_bind
      iapply swp_read_pte_ctx cpu dq c sie hok _ addr.1 addr.2 (.own 1) (word ppn a d)
      iframe Hc Htok Hleaf
      inext
      iintro Hc Htok Hleaf
      sail_norm
      simp only [ext,target,leaf,globalBit,permits,valid]
      conf_cases Hc
      swp_run 100
      conf_intro Hc
      have hp : BitVec.setWidth 44 (BitVec.setWidth 45 ppn) = ppn := by
        rw [BitVec.setWidth_setWidth_of_le ppn (by decide),BitVec.setWidth_eq]
      have hb : page_based_mem_type_forwards (_get_PTE_Ext_PBMT 0#10) = pure .PBMT_PMA := rfl
      simp only [hp,hb]
      by_cases h : (BitVec.extractLsb' 62 1 c.menvcfg == 0#1) = true
      all_goals
        simp only [h,↓reduceIte]
        swp_run 10
        unfold output PagingMode.kptWalkOut
        iapply HΦ $$ Hc Htok Hpath Hleaf

end MachCSL.BootFetch
