import MachCSL.Supervisor.Cache

/-! Translation on a miss. The TLB receives the exact post-CAS
word, even when the G bit is set. -/
namespace MachCSL.SupervisorLeaf
open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode Std
open Sail LeanRV64D LeanRV64D.Functions

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

variable [Board] [TorRam] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
variable [CurCtx]

theorem miss (l : SupervisorLeaf) (m : PagingMode) (cpu : CPU) (dq : DFrac)
    (c : MConf) (sie : Bool) (hok : SConfPhys (GF := GF) c sie)
    (adue : BitVec.extractLsb' 61 1 c.menvcfg = 1#1)
    (tlb : Tlb) (path : OwnedPath) (vpn : BitVec m.vpnBits)
    (ok : path.valid vpn m.rootLevel) (acc : MemoryAccessType mem_payload)
    (hacc : kernelAccess acc) (mxr do_sum : Bool) (a d : BitVec 1)
    (allow : l.perm.allows acc = true) (u : Unit)
    (Φ : Result (BitVec 44 × page_based_mem_type × Unit) (PTW_Error × Unit) → IProp GF) :
    confCells cpu dq .Supervisor c ∗ ctxTok cpu curCtx ∗ path.ptrs vpn m.rootLevel ∗
    bytesPointsTo (path.addr vpn 0) 8 (DFrac.own 1) (l.word a d) ∗
    Register.tlb ↦ᵣ[cpu] tlb ∗
    (confCells cpu dq .Supervisor c -∗ ctxTok cpu curCtx -∗ path.ptrs vpn m.rootLevel -∗
      bytesPointsTo (path.addr vpn 0) 8 (DFrac.own 1) (l.word 1 (dirty d acc)) -∗
      Register.tlb ↦ᵣ[cpu] (l.fill tlb vpn 1 (dirty d acc) (path.addr vpn 0)) -∗
      Φ (.Ok (l.ppn,.PBMT_PMA,u)))
    ⊢ swp cpu (m.translate_TLB_miss 0#16 (path.base m.rootLevel) vpn acc .Supervisor mxr do_sum u) Φ := by
  have walkEq := m.pt_walk_eq
  have rootEq := m.get_root_level_eq
  have addEq := m.add_to_TLB_eq
  have read := l.walk m cpu dq c sie hok path vpn m.rootLevel ok acc hacc mxr do_sum
    a d allow u (DFrac.own 1)
  have cache := l.add m (GF := GF) cpu tlb vpn 1 (dirty d acc) (path.addr vpn 0)
  cases m
  all_goals
    simp only [PagingMode.width,PagingMode.vpnBits,Nat.reduceAdd,Nat.reduceSub]
      at walkEq rootEq addEq read
    iintro ⟨Hc,Htok,Hpath,Hleaf,Htlb,HΦ⟩
    unfold PagingMode.translate_TLB_miss Functions.translate_TLB_miss
    simp only [PagingMode.width,Nat.reduceAdd]
    reduce_closed_widths
    swp_run 20
    erw [walkEq,rootEq]
    iapply swp_bind
    iapply read
    iframe Hc Htok Hpath Hleaf
    inext
    iintro Hc Htok Hpath Hleaf
    unfold out PagingMode.kptWalkOut
    swp_run 20
    iapply swp_bind
    iapply l.update cpu dq c sie hok adue acc hacc _ (ok 0 (Nat.zero_le _)) a d u
    iframe Hc Htok Hleaf
    iintro Hc Htok Hleaf
    unfold writeback
    cases changed : changes a d acc
    case' false =>
      obtain ⟨ha,hd⟩ := unchanged changed
      rw [ha,hd]
      rw [hd] at cache
    all_goals
      swp_run 20
      erw [addEq]
      iapply swp_bind
      iapply cache
      iframe Htlb
      inext
      iintro Htlb
      swp_run 20
      iapply HΦ $$ Hc Htok Hpath Hleaf Htlb

end MachCSL.SupervisorLeaf
