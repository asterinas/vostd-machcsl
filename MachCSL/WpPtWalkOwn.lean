import MachCSL.WpPtWalkVia
import MachCSL.WpPtWalk

namespace MachCSL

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
theorem swp_translate_TLB_hit_kptE [CurCtx] (cpu : CPU) (dq : DFrac) (c : MConf) (sie : Bool)
    (hok : SConfPhys (GF := GF) c sie) (hadue : BitVec.extractLsb' 61 1 c.menvcfg = 1#1)
    (t : PTree) (M : RegMapF (BitVec 64)) (tlb : Tlb) (vpn : BitVec 27)
    (acc : MemoryAccessType mem_payload) (hacc : kernelAccess acc) (mxr do_sum : Bool)
    (i : Nat) (ent : TLB_Entry) (hi : i = tlbHash vpn) (hget : tlb[tlbHash vpn]'(tlbHash_lt vpn) = some ent)
    (addr : BitVec 64) (ppn : BitVec 44) (perm : KPerm) (a d a' d' : BitVec 1)
    (hw : t.walk 2 vpn = some (addr, kLeaf ppn perm a d))
    (hent : ent = tlbEntryOf 0#16 vpn ppn (kLeaf ppn perm a' d') addr)
    (huse : update_PTE_Bits (tlb_get_pte 8 ent) acc .S_Stage = Pure.pure none)
    (hperm : perm.allows acc = true) (u : Unit)
    (Φ : Result (BitVec 44 × page_based_mem_type × Unit) (PTW_Error × Unit) → IProp GF) :
    confCells cpu dq Privilege.Supervisor c ∗ kptOn t M ∗ ctxTok cpu curCtx ∗ Register.tlb ↦ᵣ[cpu] tlb ∗
    (confCells cpu dq Privilege.Supervisor c -∗ ctxTok cpu curCtx -∗
        ∀ (tlb' : Tlb), Register.tlb ↦ᵣ[cpu] tlb' -∗ ⌜tlbAfterE tlb tlb' vpn ppn perm addr⌝ -∗
        Φ (.Ok (ppn, page_based_mem_type.PBMT_PMA, u)))
    ⊢ swp cpu (translate_TLB_hit39 0#16 vpn acc Privilege.Supervisor mxr do_sum u i ent) Φ := by
  iintro ⟨HmConf, #Hkpt, Htok, Htlb, HΦ⟩
  subst hent
  rw [tlb_get_pte_tlbEntryOf] at huse
  iapply (swp_translate_TLB_cached cpu dq c vpn acc hacc mxr do_sum i addr ppn perm a' d' hperm huse u)
  iframe HmConf
  iintro HmConf
  iapply HΦ $$ HmConf Htok %tlb Htlb
  ipureintro; exact Or.inl rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **A TLB miss walking the SHARED kernel table**, without any claim about
the rest of the TLB: the walk, the write-back, the kernel entry cached. -/
theorem swp_translate_TLB_miss_kptE [CurCtx] (cpu : CPU) (dq : DFrac) (c : MConf) (sie : Bool)
    (hok : SConfPhys (GF := GF) c sie) (hadue : BitVec.extractLsb' 61 1 c.menvcfg = 1#1)
    (t : PTree) (M : RegMapF (BitVec 64)) (tlb : Tlb) (vpn : BitVec 27)
    (acc : MemoryAccessType mem_payload) (hacc : kernelAccess acc) (mxr do_sum : Bool)
    (addr : BitVec 64) (ppn : BitVec 44) (perm : KPerm) (hmaps : t.maps vpn addr ppn perm)
    (hperm : perm.allows acc = true) (u : Unit)
    (Φ : Result (BitVec 44 × page_based_mem_type × Unit) (PTW_Error × Unit) → IProp GF) :
    confCells cpu dq Privilege.Supervisor c ∗ kptOn t M ∗ ctxTok cpu curCtx ∗ Register.tlb ↦ᵣ[cpu] tlb ∗
    (confCells cpu dq Privilege.Supervisor c -∗ ctxTok cpu curCtx -∗
        ∀ (tlb' : Tlb), Register.tlb ↦ᵣ[cpu] tlb' -∗ ⌜tlbAfterE tlb tlb' vpn ppn perm addr⌝ -∗
        Φ (.Ok (ppn, page_based_mem_type.PBMT_PMA, u)))
    ⊢ swp cpu (translate_TLB_miss39 0#16 t.base vpn acc Privilege.Supervisor mxr do_sum u) Φ := by
  iintro ⟨HmConf, #Hkpt, Htok, Htlb, HΦ⟩
  icases ctxTok_cases cpu curCtx $$ Htok with ⟨Hctx, %r0, Hfrag⟩
  iapply (swp_translate_TLB_miss_shared cpu dq c sie hok hadue t M tlb vpn acc hacc mxr do_sum
    addr ppn perm hmaps hperm u r0)
  iframe HmConf Hkpt Hctx Hfrag Htlb
  iintro HmConf Hctx %r Hfrag %a %d Htlb
  iapply HΦ $$ HmConf [Hctx Hfrag] %_ Htlb
  · iapply ctxTok_intro cpu curCtx r; iframe Hctx Hfrag
  · ipureintro; exact Or.inr ⟨a, d, rfl⟩

end MachCSL
