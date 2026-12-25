import MachCSL.WpPtWalkOwned
import MachCSL.WpPtWalk

namespace MachCSL

variable [platform : Board] [TorRam]

open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode Std
open Sail
open Sail.ArchSem (InstructionEffect)
open Sail.ArchSem (FreeM)
open LeanRV64D LeanRV64D.Functions

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
/-- **A TLB hit on an entry caching a leaf of the SHARED kernel table**
(`kptOn`), without any claim about the rest of the TLB. Hits requiring
an A/D update are routed to the shared miss rule before this call. -/
theorem PagingMode.swp_translate_TLB_hit_kptE (m : PagingMode) [CurCtx] (cpu : CPU) (dq : DFrac) (c : MConf) (sie : Bool)
    (_hok : SConfPhys (GF := GF) c sie) (_hadue : BitVec.extractLsb' 61 1 c.menvcfg = 1#1)
    (t : PTree) (M : RegMapF (BitVec 64)) (tlb : Tlb) (vpn : BitVec m.vpnBits)
    (acc : MemoryAccessType mem_payload) (hacc : kernelAccess acc) (mxr do_sum : Bool)
    (i : Nat) (ent : TLB_Entry) (_hi : i = tlbHash vpn) (_hget : tlb[tlbHash vpn]'(tlbHash_lt vpn) = some ent)
    (addr : BitVec 64) (ppn : BitVec 44) (perm : KPerm) (a d a' d' : BitVec 1)
    (_hw : t.walk m.rootLevel vpn = some (addr, kLeaf ppn perm a d))
    (hent : ent = m.kptEntry t vpn ppn (kLeaf ppn perm a' d') addr)
    (huse : update_PTE_Bits (tlb_get_pte 8 ent) acc .S_Stage = Pure.pure none)
    (hperm : perm.allows acc = true) (u : Unit)
    (Φ : Result (BitVec 44 × page_based_mem_type × Unit) (PTW_Error × Unit) → IProp GF) :
    confCells cpu dq Privilege.Supervisor c ∗ m.kptOn t M ∗ ctxTok cpu curCtx ∗ Register.tlb ↦ᵣ[cpu] tlb ∗
    (confCells cpu dq Privilege.Supervisor c -∗ ctxTok cpu curCtx -∗
        ∀ (tlb' : Tlb), Register.tlb ↦ᵣ[cpu] tlb' -∗ ⌜∃ a d, pageTlbAfter (t.leafLevel m.rootLevel vpn) tlb tlb' vpn ppn perm a d addr⌝ -∗
        Φ (.Ok (m.kptPpn t vpn ppn, page_based_mem_type.PBMT_PMA, u)))
    ⊢ swp cpu (m.translate_TLB_hit 0#16 vpn acc Privilege.Supervisor mxr do_sum u i ent) Φ := by
  iintro ⟨HmConf, #Hkpt, Htok, Htlb, HΦ⟩
  subst hent
  unfold PagingMode.kptEntry PagingMode.kptPpn at huse ⊢
  rw [tlb_get_pte_pageEntry] at huse
  iapply (m.swp_translate_TLB_page_cached cpu dq c vpn vpn (t.leafLevel m.rootLevel vpn)
    (t.pageLevel_le _ vpn) acc hacc mxr do_sum i addr ppn perm a' d' hperm huse u)
  iframe HmConf
  iintro HmConf
  iapply HΦ $$ HmConf Htok %tlb Htlb
  ipureintro; exact ⟨a, d, Or.inl rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **A TLB miss walking the SHARED kernel table**, without any claim about
the rest of the TLB: the walk, the write-back, the kernel entry cached. -/
theorem PagingMode.swp_translate_TLB_miss_kptE (m : PagingMode) [CurCtx] (cpu : CPU) (dq : DFrac) (c : MConf) (sie : Bool)
    (hok : SConfPhys (GF := GF) c sie) (hadue : BitVec.extractLsb' 61 1 c.menvcfg = 1#1)
    (t : PTree) (M : RegMapF (BitVec 64)) (tlb : Tlb) (vpn : BitVec m.vpnBits)
    (acc : MemoryAccessType mem_payload) (hacc : kernelAccess acc) (mxr do_sum : Bool)
    (addr : BitVec 64) (ppn : BitVec 44) (perm : KPerm) (hmaps : m.maps t vpn addr ppn perm)
    (hperm : perm.allows acc = true) (u : Unit)
    (Φ : Result (BitVec 44 × page_based_mem_type × Unit) (PTW_Error × Unit) → IProp GF) :
    confCells cpu dq Privilege.Supervisor c ∗ m.kptOn t M ∗ ctxTok cpu curCtx ∗ Register.tlb ↦ᵣ[cpu] tlb ∗
    (confCells cpu dq Privilege.Supervisor c -∗ ctxTok cpu curCtx -∗
        ∀ (tlb' : Tlb), Register.tlb ↦ᵣ[cpu] tlb' -∗ ⌜∃ a d, pageTlbAfter (t.leafLevel m.rootLevel vpn) tlb tlb' vpn ppn perm a d addr⌝ -∗
        Φ (.Ok (m.kptPpn t vpn ppn, page_based_mem_type.PBMT_PMA, u)))
    ⊢ swp cpu (m.translate_TLB_miss 0#16 t.base vpn acc Privilege.Supervisor mxr do_sum u) Φ := by
  iintro ⟨HmConf, #Hkpt, Htok, Htlb, HΦ⟩
  icases ctxTok_cases cpu curCtx $$ Htok with ⟨Hctx, %r0, Hfrag⟩
  iapply (m.swp_translate_TLB_miss_shared cpu dq c sie hok hadue t M tlb vpn acc hacc mxr do_sum
    addr ppn perm hmaps hperm u r0)
  iframe HmConf Hkpt Hctx Hfrag Htlb
  iintro HmConf Hctx %r Hfrag %a %d Htlb
  iapply HΦ $$ HmConf [Hctx Hfrag] %_ Htlb
  · iapply ctxTok_intro cpu curCtx r; iframe Hctx Hfrag
  · ipureintro; exact ⟨a, d, Or.inr rfl⟩

abbrev swp_translate_TLB_hit_kptE [CurCtx] := PagingMode.sv39.swp_translate_TLB_hit_kptE (GF := GF)
abbrev swp_translate_TLB_miss_kptE [CurCtx] := PagingMode.sv39.swp_translate_TLB_miss_kptE (GF := GF)

end MachCSL
