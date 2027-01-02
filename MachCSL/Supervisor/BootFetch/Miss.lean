import MachCSL.Supervisor.BootFetch.Walk
import MachCSL.Supervisor.BootFetch.Cache

/-! An access with no usable entry walks the new root.
A physical compare-and-swap updates A and, for writes, D as needed. -/
namespace MachCSL.BootFetch
open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode Std
open Sail LeanRV64D LeanRV64D.Functions

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

variable [Board] [TorRam] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
variable [CurCtx]
open SupervisorLeaf (changes dirty unchanged)

theorem touch (kind : Operation) (cpu : CPU) (dq : DFrac) (c : MConf) (sie : Bool)
    (hok : SConfPhys (GF := GF) c sie) (adue : BitVec.extractLsb' 61 1 c.menvcfg = 1#1)
    (addr : BitVec 64) (ok : pteAddrOk addr) (ppn : BitVec 44) (a d : BitVec 1)
    (Φ : Result (Option (BitVec 64)) PTW_Error → IProp GF) :
    confCells cpu dq .Supervisor c ∗ ctxTok cpu curCtx ∗
    bytesPointsTo addr 8 (.own 1) (word ppn a d) ∗
    (confCells cpu dq .Supervisor c -∗ ctxTok cpu curCtx -∗
      bytesPointsTo addr 8 (.own 1) (word ppn 1 (dirty d kind.access)) -∗ Φ (.Ok (updated kind ppn a d)))
    ⊢ swp cpu (update_and_write_pte (.Physaddr addr) 8 (word ppn a d) kind.access .S_Stage ()) Φ := by
  iintro ⟨Hc,Htok,Hleaf,HΦ⟩
  unfold update_and_write_pte
  rw [updateBits]
  unfold updated
  cases changed : changes a d kind.access
  · obtain ⟨ha,hd⟩ := unchanged changed
    rw [ha,hd]
    swp_run 20
    iapply HΦ $$ Hc Htok Hleaf
  sail_norm
  iapply swp_bind
  iapply swp_hw_updates_pte_own cpu dq c adue
  iframe Hc
  inext
  iintro Hc
  sail_norm
  iapply swp_cas_pte_ctx cpu dq c sie hok addr ok.1 ok.2
    (word ppn a d) (word ppn 1 (dirty d kind.access))
  iframe Hc Htok Hleaf
  inext
  iintro Hc Htok Hleaf
  iapply HΦ $$ Hc Htok Hleaf

theorem miss (kind : Operation) (m : PagingMode) (cpu : CPU) (dq : DFrac) (cfg : MConf) (sie : Bool)
    (hok : SConfPhys (GF := GF) cfg sie) (adue : BitVec.extractLsb' 61 1 cfg.menvcfg = 1#1)
    (tlb : Tlb) (path : OwnedPath) (vpn : BitVec m.vpnBits) (ok : path.valid vpn m.rootLevel)
    (mxr do_sum : Bool) (ppn : BitVec 44) (a d : BitVec 1)
    (Φ : Result (BitVec 44 × page_based_mem_type × Unit) (PTW_Error × Unit) → IProp GF) :
    confCells cpu dq .Supervisor cfg ∗ ctxTok cpu curCtx ∗ path.ptrs vpn m.rootLevel ∗
    bytesPointsTo (path.addr vpn 0) 8 (.own 1) (word ppn a d) ∗
    Register.tlb ↦ᵣ[cpu] tlb ∗
    (confCells cpu dq .Supervisor cfg -∗ ctxTok cpu curCtx -∗ path.ptrs vpn m.rootLevel -∗
      bytesPointsTo (path.addr vpn 0) 8 (.own 1) (word ppn 1 (dirty d kind.access)) -∗
      Register.tlb ↦ᵣ[cpu] (fill tlb vpn ppn (dirty d kind.access) (path.addr vpn 0)) -∗
      Φ (.Ok (ppn,.PBMT_PMA,())))
    ⊢ swp cpu (m.translate_TLB_miss 0#16 (path.base m.rootLevel) vpn kind.access .Supervisor mxr do_sum ()) Φ := by
  have step := m.pt_walk_eq
  have depth := m.get_root_level_eq
  have insert := m.add_to_TLB_eq
  have read := walk kind m cpu dq cfg sie hok path vpn m.rootLevel ok mxr do_sum ppn a d
  have cache := add m (GF := GF) cpu tlb vpn ppn (dirty d kind.access) (path.addr vpn 0)
  cases m
  all_goals
    simp only [PagingMode.width,PagingMode.vpnBits,Nat.reduceAdd,Nat.reduceSub] at step depth insert read
    iintro ⟨Hc,Htok,Hpath,Hleaf,Htlb,HΦ⟩
    unfold PagingMode.translate_TLB_miss Functions.translate_TLB_miss
    simp only [PagingMode.width,Nat.reduceAdd]
    reduce_closed_widths
    swp_run 20
    erw [step,depth]
    iapply swp_bind
    iapply read
    iframe Hc Htok Hpath Hleaf
    inext
    iintro Hc Htok Hpath Hleaf
    unfold output PagingMode.kptWalkOut
    swp_run 20
    iapply swp_bind
    iapply touch kind cpu dq cfg sie hok adue _ (ok 0 (Nat.zero_le _)) ppn a d
    iframe Hc Htok Hleaf
    iintro Hc Htok Hleaf
    unfold updated
    cases changed : changes a d kind.access
    case' false =>
      obtain ⟨ha,hd⟩ := unchanged changed
      rw [ha,hd]
      rw [hd] at cache
    all_goals
      swp_run 20
      erw [insert]
      iapply swp_bind
      iapply cache
      iframe Htlb
      inext
      iintro Htlb
      swp_run 20
      iapply HΦ $$ Hc Htok Hpath Hleaf Htlb

end MachCSL.BootFetch
