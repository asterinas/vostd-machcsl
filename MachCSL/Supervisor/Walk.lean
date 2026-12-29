import MachCSL.SupervisorLeaf
import MachCSL.WpPtWalkOwned

/-! Walk an owned supervisor mapping in Sv39, Sv48, or Sv57. The
pointer words use the existing software-bit rule. The final word
provides the G bit in the actual Sail walk result. -/
namespace MachCSL.SupervisorLeaf
open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode Std
open Sail LeanRV64D LeanRV64D.Functions

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def out (l : SupervisorLeaf) (m : PagingMode) (a d : BitVec 1) (addr : BitVec 64) :
    PTW_Output m.width :=
  { m.kptWalkOut l.ppn (l.word a d) addr with global := l.global }

variable [Board] [TorRam] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
variable [CurCtx]

private theorem walkLeaf (l : SupervisorLeaf) (m : PagingMode)
    (cpu : CPU) (dq : DFrac) (c : MConf) (sie : Bool)
    (hok : SConfPhys (GF := GF) c sie) (base : BitVec 44) (vpn : BitVec m.vpnBits)
    (acc : MemoryAccessType mem_payload) (hacc : kernelAccess acc) (mxr do_sum : Bool)
    (a d : BitVec 1) (allow : l.perm.allows acc = true) (u : Unit)
    (dq0 : DFrac) (ok : pteAddrOk (pteAddr base (vpnIdx vpn 0)))
    (Φ : Result (PTW_Output m.width × Unit) (PTW_Error × Unit) → IProp GF) :
    confCells cpu dq .Supervisor c ∗ ctxTok cpu curCtx ∗
    bytesPointsTo (pteAddr base (vpnIdx vpn 0)) 8 dq0 (l.word a d) ∗
    ▷ (confCells cpu dq .Supervisor c -∗ ctxTok cpu curCtx -∗
        bytesPointsTo (pteAddr base (vpnIdx vpn 0)) 8 dq0 (l.word a d) -∗
        Φ (.Ok (l.out m a d (pteAddr base (vpnIdx vpn 0)),u)))
    ⊢ swp cpu (m.pt_walk vpn acc .Supervisor mxr do_sum base 0 false u) Φ := by
  iintro ⟨Hc,Htok,Hleaf,HΦ⟩
  unfold PagingMode.pt_walk
  erw [Functions.pt_walk]
  cases m
  all_goals
    simp only [PagingMode.width,Nat.reduceAdd,Functions.pagesize_bits,translate_PTE_addr]
    reduce_closed_widths
    swp_run 40
    reduce_closed_widths
    erw [pteAddr_add base (vpnIdx vpn 0)]
    iapply swp_bind
    iapply swp_read_pte_ctx cpu dq c sie hok _ ok.1 ok.2 dq0 (l.word a d)
    iframe Hc Htok Hleaf
    inext
    iintro Hc Htok Hleaf
    sail_norm
    simp only [l.ext_word,l.ppn_word,l.is_leaf,l.is_global,l.permission,l.word_valid]
    swp_run 60
    iapply swp_bind
    iapply swp_check_PTE_permission_kLeaf cpu acc hacc mxr do_sum l.ppn l.perm a d allow
    conf_cases Hc
    swp_run 40
    conf_intro Hc
    have hp : BitVec.setWidth 44 (BitVec.setWidth 45 l.ppn) = l.ppn := by
      rw [BitVec.setWidth_setWidth_of_le l.ppn (by decide),BitVec.setWidth_eq]
    have hb : page_based_mem_type_forwards (_get_PTE_Ext_PBMT 0#10) = pure .PBMT_PMA := rfl
    simp only [hp,hb]
    by_cases h : (BitVec.extractLsb' 62 1 c.menvcfg == 0#1) = true
    all_goals
      simp only [h,↓reduceIte]
      swp_run 10
      unfold out PagingMode.kptWalkOut
      iapply HΦ $$ Hc Htok Hleaf

theorem walk (l : SupervisorLeaf) (m : PagingMode) (cpu : CPU) (dq : DFrac)
    (c : MConf) (sie : Bool) (hok : SConfPhys (GF := GF) c sie)
    (path : OwnedPath) (vpn : BitVec m.vpnBits) (level : Nat) (ok : path.valid vpn level)
    (acc : MemoryAccessType mem_payload) (hacc : kernelAccess acc) (mxr do_sum : Bool)
    (a d : BitVec 1) (allow : l.perm.allows acc = true) (u : Unit) (dq0 : DFrac)
    (Φ : Result (PTW_Output m.width × Unit) (PTW_Error × Unit) → IProp GF) :
    confCells cpu dq .Supervisor c ∗ ctxTok cpu curCtx ∗ path.ptrs vpn level ∗
    bytesPointsTo (path.addr vpn 0) 8 dq0 (l.word a d) ∗
    ▷ (confCells cpu dq .Supervisor c -∗ ctxTok cpu curCtx -∗ path.ptrs vpn level -∗
        bytesPointsTo (path.addr vpn 0) 8 dq0 (l.word a d) -∗
        Φ (.Ok (l.out m a d (path.addr vpn 0),u)))
    ⊢ swp cpu (m.pt_walk vpn acc .Supervisor mxr do_sum (path.base level) level false u) Φ := by
  induction level with
  | zero =>
    iintro ⟨Hc,Htok,Hpath,Hleaf,HΦ⟩
    iapply l.walkLeaf m cpu dq c sie hok (path.base 0) vpn acc hacc mxr do_sum
      a d allow u dq0 (ok 0 (by decide))
    iframe Hc Htok Hleaf
    inext
    iintro Hc Htok Hleaf
    iapply HΦ $$ Hc Htok Hpath Hleaf
  | succ j ih =>
    simp only [OwnedPath.ptrs]
    iintro ⟨Hc,Htok,⟨Hword,Hpath⟩,Hleaf,HΦ⟩
    iapply m.swp_pt_walk_ptr_own cpu dq c sie hok (path.base (j+1)) (path.base j) vpn j
      acc mxr do_sum u (path.frac (j+1)) (path.rsw (j+1)) (ok _ (Nat.le_refl _))
    iframe Hc Htok Hword
    inext
    iintro Hc Htok Hword
    iapply ih (fun k hk => ok k (Nat.le_succ_of_le hk))
    iframe Hc Htok Hpath Hleaf
    inext
    iintro Hc Htok Hpath Hleaf
    iapply HΦ $$ Hc Htok [Hword Hpath] Hleaf
    iframe Hword Hpath

end MachCSL.SupervisorLeaf
