import MachCSL.WpKptWalk
import MachCSL.WpPtWalkVia

/-! S-stage translation over the shared kernel table. A usable cached entry
is read-only. Both a miss and a hit needing A/D bits use a checked memory
walk. The success rule records exactly which entry is cached. -/

namespace MachCSL

open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode Std
open Sail
open Sail.ArchSem (InstructionEffect)
open LeanRV64D LeanRV64D.Functions

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

theorem PagingMode.swp_pt_walk_kpt (m : PagingMode) [CurCtx] (cpu : CPU) (dq : DFrac) (c : MConf) (sie : Bool)
    (hok : SConfPhys (GF := GF) c sie) (t : PTree) (M : RegMapF (BitVec 64)) (vpn : BitVec m.vpnBits)
    (acc : MemoryAccessType mem_payload) (hacc : kernelAccess acc) (mxr do_sum : Bool)
    (addr : BitVec 64) (ppn : BitVec 44) (perm : KPerm) (hmaps : m.maps t vpn addr ppn perm)
    (hperm : perm.allows acc = true) (u : Unit)
    (Φ : Result (PTW_Output m.width × Unit) (PTW_Error × Unit) → IProp GF) :
    confCells cpu dq Privilege.Supervisor c ∗ m.kptOn t M ∗ ownCtx cpu curCtx ∗
    ▷ (confCells cpu dq Privilege.Supervisor c -∗ ownCtx cpu curCtx -∗
        ∀ (a d : BitVec 1), Φ (.Ok (m.kptWalkOut ppn (kLeaf ppn perm a d) addr, u)))
    ⊢ swp cpu (m.pt_walk vpn acc Privilege.Supervisor mxr do_sum t.base m.rootLevel false u) Φ := by
  iintro ⟨HmConf, #Hkpt, Hctx, HΦ⟩
  rw [← bind_pure (m.pt_walk vpn acc .Supervisor mxr do_sum t.base m.rootLevel false u)]
  let P : IProp GF := iprop% confCells cpu dq .Supervisor c -∗ ownCtx cpu curCtx -∗
    ∀ (a d : BitVec 1), Φ (.Ok (m.kptWalkOut ppn (kLeaf ppn perm a d) addr, u))
  iapply (m.swp_pt_walk_kpt_retry cpu dq c sie hok t M vpn acc hacc mxr do_sum addr ppn perm hmaps hperm u P)
  iframe HmConf Hkpt Hctx
  isplitl [HΦ]
  · unfold P; iexact HΦ
  imodintro
  iintro %a %d Hctx HmConf HP
  iapply swpRetry_of_swp
  iapply swp_ret
  unfold P
  iapply HP $$ HmConf Hctx %a %d

theorem PagingMode.swp_translate_TLB_miss_shared (m : PagingMode) [CurCtx] (cpu : CPU) (dq : DFrac) (c : MConf) (sie : Bool)
    (hok : SConfPhys (GF := GF) c sie) (hadue : BitVec.extractLsb' 61 1 c.menvcfg = 1#1)
    (t : PTree) (M : RegMapF (BitVec 64)) (tlb : Tlb) (vpn : BitVec m.vpnBits)
    (acc : MemoryAccessType mem_payload) (hacc : kernelAccess acc) (mxr do_sum : Bool)
    (addr : BitVec 64) (ppn : BitVec 44) (perm : KPerm) (hmaps : m.maps t vpn addr ppn perm)
    (hperm : perm.allows acc = true) (u : Unit)
    (r0 : Option Resv) (Φ : Result (BitVec 44 × page_based_mem_type × Unit) (PTW_Error × Unit) → IProp GF) :
    confCells cpu dq Privilege.Supervisor c ∗ m.kptOn t M ∗ ownCtx cpu curCtx ∗ resvFragAny cpu r0 ∗
    Register.tlb ↦ᵣ[cpu] tlb ∗
    (confCells cpu dq Privilege.Supervisor c -∗ ownCtx cpu curCtx -∗
        ∀ (r : Option Resv), resvFragAny cpu r -∗
        ∀ (a d : BitVec 1), Register.tlb ↦ᵣ[cpu]
          (vectorUpdate tlb (tlbHash vpn) (some (tlbEntryOf 0#16 vpn ppn (kLeaf ppn perm a d) addr))) -∗
        Φ (.Ok (ppn, page_based_mem_type.PBMT_PMA, u)))
    ⊢ swp cpu (m.translate_TLB_miss 0#16 t.base vpn acc Privilege.Supervisor mxr do_sum u) Φ := by
  iintro ⟨HmConf, #Hkpt, Hctx, Hfrag, Htlb, HΦ⟩
  unfold PagingMode.translate_TLB_miss Functions.translate_TLB_miss
  reduce_closed_widths
  swp_run 20
  erw [m.pt_walk_eq, m.get_root_level_eq]
  let P : IProp GF := iprop% resvFragAny cpu r0 ∗ Register.tlb ↦ᵣ[cpu] tlb ∗
    (confCells cpu dq Privilege.Supervisor c -∗ ownCtx cpu curCtx -∗
        ∀ (r : Option Resv), resvFragAny cpu r -∗
        ∀ (a d : BitVec 1), Register.tlb ↦ᵣ[cpu]
          (vectorUpdate tlb (tlbHash vpn) (some (tlbEntryOf 0#16 vpn ppn (kLeaf ppn perm a d) addr))) -∗
        Φ (.Ok (ppn, page_based_mem_type.PBMT_PMA, u)))
  iapply (m.swp_pt_walk_kpt_retry cpu dq c sie hok t M vpn acc hacc mxr do_sum addr ppn perm hmaps hperm u P)
  iframe HmConf Hkpt Hctx
  isplitl [Hfrag Htlb HΦ]
  · inext
    unfold P
    iframe Hfrag Htlb HΦ
  imodintro
  iintro %a %d Hctx HmConf HP
  obtain ⟨a₀, d₀, hw⟩ := hmaps
  have hmem := PTree.walk_mem_entries m.rootLevel t vpn _ _ hw
  have hwrite := m.swp_update_and_write_pte_kpt cpu dq c sie hok hadue t M addr acc hacc
    ppn perm a d a₀ d₀ hmem r0
  have hadd := m.swp_add_to_TLB_kpt (GF := GF) cpu tlb vpn ppn
  have addEq := m.add_to_TLB_eq
  cases m
  all_goals
    simp only [PagingMode.width, PagingMode.vpnBits, Nat.reduceAdd, Nat.reduceSub] at addEq ⊢
    reduce_closed_widths
    unfold PagingMode.kptWalkOut
    swp_run 20
    iapply swpRetry_bind
    iapply hwrite
    icases HP with ⟨Hfrag, Htlb, HΦ⟩
    iframe HmConf Hkpt Hfrag
    isplit
    · iintro HmConf %r Hfrag %p %hp
      cases p with
      | none =>
        swp_run 20
        erw [addEq]
        iapply swp_bind
        iapply (hadd (kLeaf ppn perm a d) addr)
        iframe Htlb
        inext
        iintro Htlb
        swp_run 20
        iapply HΦ $$ HmConf Hctx %r Hfrag %a %d Htlb
      | some p =>
        obtain ⟨a2, d2, rfl⟩ := hp
        swp_run 20
        erw [addEq]
        iapply swp_bind
        iapply (hadd (kLeaf ppn perm a2 d2) addr)
        iframe Htlb
        inext
        iintro Htlb
        swp_run 20
        iapply HΦ $$ HmConf Hctx %r Hfrag %a2 %d2 Htlb
    · iintro HmConf Hfrag
      unfold P
      iframe Hctx HmConf Hfrag Htlb HΦ

theorem PagingMode.swp_translate_TLB_miss_kpt (m : PagingMode) [CurCtx] (cpu : CPU) (dq : DFrac) (c : MConf) (sie : Bool)
    (hok : SConfPhys (GF := GF) c sie) (hadue : BitVec.extractLsb' 61 1 c.menvcfg = 1#1)
    (t : PTree) (M : RegMapF (BitVec 64)) (tlb : Tlb) (htlb : m.tlbOk t tlb) (vpn : BitVec m.vpnBits)
    (acc : MemoryAccessType mem_payload) (hacc : kernelAccess acc) (mxr do_sum : Bool)
    (addr : BitVec 64) (ppn : BitVec 44) (perm : KPerm) (hmaps : m.maps t vpn addr ppn perm)
    (hperm : perm.allows acc = true) (u : Unit)
    (r0 : Option Resv) (Φ : Result (BitVec 44 × page_based_mem_type × Unit) (PTW_Error × Unit) → IProp GF) :
    confCells cpu dq Privilege.Supervisor c ∗ m.kptOn t M ∗ ownCtx cpu curCtx ∗ resvFragAny cpu r0 ∗
    Register.tlb ↦ᵣ[cpu] tlb ∗
    (confCells cpu dq Privilege.Supervisor c -∗ ownCtx cpu curCtx -∗
        ∀ (r : Option Resv), resvFragAny cpu r -∗
        ∀ (tlb' : Tlb), Register.tlb ↦ᵣ[cpu] tlb' -∗ ⌜m.tlbOk t tlb'⌝ -∗
        Φ (.Ok (ppn, page_based_mem_type.PBMT_PMA, u)))
    ⊢ swp cpu (m.translate_TLB_miss 0#16 t.base vpn acc Privilege.Supervisor mxr do_sum u) Φ := by
  iintro ⟨HmConf, #Hkpt, Hctx, Hfrag, Htlb, HΦ⟩
  iapply (m.swp_translate_TLB_miss_shared cpu dq c sie hok hadue t M tlb vpn acc hacc mxr do_sum
    addr ppn perm hmaps hperm u r0)
  iframe HmConf Hkpt Hctx Hfrag Htlb
  iintro HmConf Hctx %r Hfrag %a %d Htlb
  iapply HΦ $$ HmConf Hctx %r Hfrag %_ Htlb
  obtain ⟨a₀, d₀, hw⟩ := hmaps
  ipureintro; exact m.tlbOk_write t tlb htlb vpn addr ppn perm a₀ d₀ a d hw

theorem PagingMode.swp_translate_TLB_hit_kpt (m : PagingMode) [CurCtx] (cpu : CPU) (dq : DFrac) (c : MConf) (sie : Bool)
    (hok : SConfPhys (GF := GF) c sie) (hadue : BitVec.extractLsb' 61 1 c.menvcfg = 1#1)
    (t : PTree) (M : RegMapF (BitVec 64)) (tlb : Tlb) (htlb : m.tlbOk t tlb) (vpn : BitVec m.vpnBits)
    (acc : MemoryAccessType mem_payload) (hacc : kernelAccess acc) (mxr do_sum : Bool)
    (i : Nat) (ent : TLB_Entry) (hres : m.lookupRes t tlb vpn (some (i, ent)))
    (huse : update_PTE_Bits (tlb_get_pte 8 ent) acc .S_Stage = Pure.pure none)
    (addr : BitVec 64) (ppn : BitVec 44) (perm : KPerm) (hmaps : m.maps t vpn addr ppn perm)
    (hperm : perm.allows acc = true) (u : Unit)
    (r0 : Option Resv) (Φ : Result (BitVec 44 × page_based_mem_type × Unit) (PTW_Error × Unit) → IProp GF) :
    confCells cpu dq Privilege.Supervisor c ∗ m.kptOn t M ∗ ownCtx cpu curCtx ∗ resvFragAny cpu r0 ∗
    Register.tlb ↦ᵣ[cpu] tlb ∗
    (confCells cpu dq Privilege.Supervisor c -∗ ownCtx cpu curCtx -∗
        ∀ (r : Option Resv), resvFragAny cpu r -∗
        ∀ (tlb' : Tlb), Register.tlb ↦ᵣ[cpu] tlb' -∗ ⌜m.tlbOk t tlb'⌝ -∗
        Φ (.Ok (ppn, page_based_mem_type.PBMT_PMA, u)))
    ⊢ swp cpu (m.translate_TLB_hit 0#16 vpn acc Privilege.Supervisor mxr do_sum u i ent) Φ := by
  iintro ⟨HmConf, #Hkpt, Hctx, Hfrag, Htlb, HΦ⟩
  obtain ⟨rfl, hget, addr₁, ppn₁, perm₁, a, d, a', d', hw, rfl⟩ := hres
  obtain ⟨rfl, rfl, rfl⟩ := m.maps_walk_inj t vpn addr addr₁ ppn ppn₁ perm perm₁ a d hmaps hw
  rw [tlb_get_pte_tlbEntryOf] at huse
  iapply (m.swp_translate_TLB_cached cpu dq c vpn acc hacc mxr do_sum _ addr₁ ppn₁ perm₁ a' d' hperm huse u)
  iframe HmConf
  iintro HmConf
  iapply HΦ $$ HmConf Hctx %r0 Hfrag %tlb Htlb %htlb

theorem PagingMode.swp_translateAddr_kpt (m : PagingMode) [CurCtx] (cpu : CPU) (dq : DFrac) (c : MConf) (sie : Bool) (root : BitVec 44)
    (hok : m.SConfKpt (GF := GF) c root sie) (t : PTree) (M : RegMapF (BitVec 64)) (hbase : t.base = root)
    (tlb : Tlb) (htlb : m.tlbOk t tlb) (va : BitVec 64)
    (hcanon : m.canonical va)
    (acc : MemoryAccessType mem_payload) (hacc : kernelAccess acc)
    (addr : BitVec 64) (ppn : BitVec 44) (perm : KPerm) (hmaps : m.maps t (m.vpnOf va) addr ppn perm)
    (hperm : perm.allows acc = true)
    (r0 : Option Resv) (Φ : Result (physaddr × page_based_mem_type × Unit) (ExceptionContext × Unit) → IProp GF) :
    confCells cpu dq Privilege.Supervisor c ∗ m.kptOn t M ∗ ownCtx cpu curCtx ∗ resvFragAny cpu r0 ∗
    Register.tlb ↦ᵣ[cpu] tlb ∗
    (confCells cpu dq Privilege.Supervisor c -∗ ownCtx cpu curCtx -∗
        ∀ (r : Option Resv), resvFragAny cpu r -∗
        ∀ (tlb' : Tlb), Register.tlb ↦ᵣ[cpu] tlb' -∗ ⌜m.tlbOk t tlb'⌝ -∗
        Φ (.Ok (physaddr.Physaddr (BitVec.setWidth 64 (ppn ++ BitVec.extractLsb' 0 12 va)),
          page_based_mem_type.PBMT_PMA, ())))
    ⊢ swp cpu (translateAddr (virtaddr.Virtaddr va) acc .Supervisor) Φ := by
  subst root
  let R : IProp GF := iprop% m.kptOn t M ∗ ownCtx cpu curCtx ∗ resvFragAny cpu r0
  let Q : IProp GF := iprop% ownCtx cpu curCtx ∗ ∃ r, resvFragAny cpu r ∗
    ∃ tlb', Register.tlb ↦ᵣ[cpu] tlb' ∗ ⌜m.tlbOk t tlb'⌝
  refine Entails.trans ?_ (m.swp_translateAddr_via cpu dq c sie t.base hok tlb va hcanon acc hacc
    ppn R Q ?_ ?_ Φ)
  · unfold R Q
    iintro ⟨HmConf, #Hkpt, Hctx, Hfrag, Htlb, HΦ⟩
    iframe HmConf Htlb Hkpt Hctx Hfrag
    iintro HmConf ⟨Hctx, %r, Hfrag, %tlb', Htlb, %htlb'⟩
    iapply HΦ $$ HmConf Hctx %r Hfrag %tlb' Htlb %htlb'
  · intro mxr do_sum i ent hhit huse Ψ
    have hres := m.lookupRes_of_hit t tlb htlb (m.vpnOf va) _ hhit
    unfold R Q
    iintro ⟨HmConf, Htlb, ⟨#Hkpt, Hctx, Hfrag⟩, HΨ⟩
    iapply (m.swp_translate_TLB_hit_kpt cpu dq c sie hok.1 hok.2.2.2.2 t M tlb htlb (m.vpnOf va)
      acc hacc mxr do_sum i ent hres huse addr ppn perm hmaps hperm () r0)
    iframe HmConf Hkpt Hctx Hfrag Htlb
    iintro HmConf Hctx %r Hfrag %tlb' Htlb %htlb'
    iapply HΨ $$ HmConf [Hctx Hfrag Htlb]
    iframe Hctx
    iexists r
    iframe Hfrag
    iexists tlb'
    iframe Htlb
    ipureintro; exact htlb'
  · intro mxr do_sum Ψ
    unfold R Q
    iintro ⟨HmConf, Htlb, ⟨#Hkpt, Hctx, Hfrag⟩, HΨ⟩
    iapply (m.swp_translate_TLB_miss_kpt cpu dq c sie hok.1 hok.2.2.2.2 t M tlb htlb (m.vpnOf va)
      acc hacc mxr do_sum addr ppn perm hmaps hperm () r0)
    iframe HmConf Hkpt Hctx Hfrag Htlb
    iintro HmConf Hctx %r Hfrag %tlb' Htlb %htlb'
    iapply HΨ $$ HmConf [Hctx Hfrag Htlb]
    iframe Hctx
    iexists r
    iframe Hfrag
    iexists tlb'
    iframe Htlb
    ipureintro; exact htlb'

/-! ## Sv39 specializations -/

abbrev swp_pt_walk_kpt [CurCtx] := PagingMode.sv39.swp_pt_walk_kpt (GF := GF)
abbrev swp_translate_TLB_miss_shared [CurCtx] := PagingMode.sv39.swp_translate_TLB_miss_shared (GF := GF)
abbrev swp_translate_TLB_miss_kpt [CurCtx] := PagingMode.sv39.swp_translate_TLB_miss_kpt (GF := GF)
abbrev swp_translate_TLB_hit_kpt [CurCtx] := PagingMode.sv39.swp_translate_TLB_hit_kpt (GF := GF)
abbrev swp_translateAddr_kpt [CurCtx] := PagingMode.sv39.swp_translateAddr_kpt (GF := GF)

end MachCSL
