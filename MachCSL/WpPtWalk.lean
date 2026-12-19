import MachCSL.WpKptWalk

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

theorem swp_pt_walk_kpt [CurCtx] (cpu : CPU) (dq : DFrac) (c : MConf) (sie : Bool)
    (hok : SConfPhys (GF := GF) c sie) (t : PTree) (M : RegMapF (BitVec 64)) (vpn : BitVec 27)
    (acc : MemoryAccessType mem_payload) (hacc : kernelAccess acc) (mxr do_sum : Bool)
    (addr : BitVec 64) (ppn : BitVec 44) (perm : KPerm) (hmaps : t.maps vpn addr ppn perm)
    (hperm : perm.allows acc = true) (u : Unit)
    (Φ : Result (PTW_Output 39 × Unit) (PTW_Error × Unit) → IProp GF) :
    confCells cpu dq Privilege.Supervisor c ∗ kptOn t M ∗ ownCtx cpu curCtx ∗
    ▷ (confCells cpu dq Privilege.Supervisor c -∗ ownCtx cpu curCtx -∗
        ∀ (a d : BitVec 1), Φ (.Ok (kptWalkOut ppn (kLeaf ppn perm a d) addr, u)))
    ⊢ swp cpu (pt_walk39 vpn acc Privilege.Supervisor mxr do_sum t.base 2 false u) Φ := by
  iintro ⟨HmConf, #Hkpt, Hctx, HΦ⟩
  rw [← bind_pure (pt_walk39 vpn acc .Supervisor mxr do_sum t.base 2 false u)]
  let P : IProp GF := iprop% confCells cpu dq .Supervisor c -∗ ownCtx cpu curCtx -∗
    ∀ (a d : BitVec 1), Φ (.Ok (kptWalkOut ppn (kLeaf ppn perm a d) addr, u))
  iapply (swp_pt_walk_kpt_retry cpu dq c sie hok t M vpn acc hacc mxr do_sum addr ppn perm hmaps hperm u P)
  iframe HmConf Hkpt Hctx
  isplitl [HΦ]
  · unfold P; iexact HΦ
  imodintro
  iintro %a %d Hctx HmConf HP
  iapply swpRetry_of_swp
  iapply swp_ret
  unfold P
  iapply HP $$ HmConf Hctx %a %d

theorem swp_translate_TLB_cached (cpu : CPU) (dq : DFrac) (c : MConf)
    (vpn : BitVec 27) (acc : MemoryAccessType mem_payload) (hacc : kernelAccess acc)
    (mxr do_sum : Bool) (i : Nat) (addr : BitVec 64) (ppn : BitVec 44) (perm : KPerm)
    (a d : BitVec 1) (hperm : perm.allows acc = true)
    (huse : update_PTE_Bits (kLeaf ppn perm a d) acc .S_Stage = Pure.pure none) (u : Unit)
    (Φ : Result (BitVec 44 × page_based_mem_type × Unit) (PTW_Error × Unit) → IProp GF) :
    confCells cpu dq .Supervisor c ∗
    (confCells cpu dq .Supervisor c -∗ Φ (.Ok (ppn, .PBMT_PMA, u)))
    ⊢ swp cpu (translate_TLB_hit39 0#16 vpn acc .Supervisor mxr do_sum u i
        (tlbEntryOf 0#16 vpn ppn (kLeaf ppn perm a d) addr)) Φ := by
  iintro ⟨HmConf, HΦ⟩
  unfold translate_TLB_hit39 translate_TLB_hit
  reduce_closed_widths
  swp_run 20
  rw [tlb_get_pte_tlbEntryOf]
  simp only [ext_of_kLeaf]
  iapply swp_bind
  iapply (swp_pte_is_invalid_kLeaf cpu dq c ppn perm a d)
  iframe HmConf
  iintro HmConf
  swp_run 20
  iapply swp_bind
  iapply (swp_check_PTE_permission_kLeaf cpu acc hacc mxr do_sum ppn perm a d hperm)
  swp_run 20
  unfold update_and_write_pte
  rw [huse, tlb_get_ppn_tlbEntryOf, tlb_get_pbmt_kLeaf]
  swp_run 20
  iapply HΦ $$ HmConf

theorem swp_translate_TLB_miss_shared [CurCtx] (cpu : CPU) (dq : DFrac) (c : MConf) (sie : Bool)
    (hok : SConfPhys (GF := GF) c sie) (hadue : BitVec.extractLsb' 61 1 c.menvcfg = 1#1)
    (t : PTree) (M : RegMapF (BitVec 64)) (tlb : Tlb) (vpn : BitVec 27)
    (acc : MemoryAccessType mem_payload) (hacc : kernelAccess acc) (mxr do_sum : Bool)
    (addr : BitVec 64) (ppn : BitVec 44) (perm : KPerm) (hmaps : t.maps vpn addr ppn perm)
    (hperm : perm.allows acc = true) (u : Unit)
    (r0 : Option Resv) (Φ : Result (BitVec 44 × page_based_mem_type × Unit) (PTW_Error × Unit) → IProp GF) :
    confCells cpu dq Privilege.Supervisor c ∗ kptOn t M ∗ ownCtx cpu curCtx ∗ resvFragAny cpu r0 ∗
    Register.tlb ↦ᵣ[cpu] tlb ∗
    (confCells cpu dq Privilege.Supervisor c -∗ ownCtx cpu curCtx -∗
        ∀ (r : Option Resv), resvFragAny cpu r -∗
        ∀ (a d : BitVec 1), Register.tlb ↦ᵣ[cpu]
          (vectorUpdate tlb (tlbHash vpn) (some (tlbEntryOf 0#16 vpn ppn (kLeaf ppn perm a d) addr))) -∗
        Φ (.Ok (ppn, page_based_mem_type.PBMT_PMA, u)))
    ⊢ swp cpu (translate_TLB_miss39 0#16 t.base vpn acc Privilege.Supervisor mxr do_sum u) Φ := by
  iintro ⟨HmConf, #Hkpt, Hctx, Hfrag, Htlb, HΦ⟩
  unfold translate_TLB_miss39 translate_TLB_miss
  reduce_closed_widths
  swp_run 20
  rw [pt_walk39_eq, show get_root_level 39 = 2 by decide]
  let P : IProp GF := iprop% resvFragAny cpu r0 ∗ Register.tlb ↦ᵣ[cpu] tlb ∗
    (confCells cpu dq Privilege.Supervisor c -∗ ownCtx cpu curCtx -∗
        ∀ (r : Option Resv), resvFragAny cpu r -∗
        ∀ (a d : BitVec 1), Register.tlb ↦ᵣ[cpu]
          (vectorUpdate tlb (tlbHash vpn) (some (tlbEntryOf 0#16 vpn ppn (kLeaf ppn perm a d) addr))) -∗
        Φ (.Ok (ppn, page_based_mem_type.PBMT_PMA, u)))
  iapply (swp_pt_walk_kpt_retry cpu dq c sie hok t M vpn acc hacc mxr do_sum addr ppn perm hmaps hperm u P)
  iframe HmConf Hkpt Hctx
  isplitl [Hfrag Htlb HΦ]
  · inext
    unfold P
    iframe Hfrag Htlb HΦ
  imodintro
  iintro %a %d Hctx HmConf HP
  obtain ⟨a₀, d₀, hw⟩ := hmaps
  have hmem := PTree.walk_mem_entries 2 t vpn _ _ hw
  unfold kptWalkOut
  swp_run 20
  iapply swpRetry_bind
  iapply (swp_update_and_write_pte_kpt cpu dq c sie hok hadue t M addr acc hacc ppn perm a d a₀ d₀ hmem r0)
  icases HP with ⟨Hfrag, Htlb, HΦ⟩
  iframe HmConf Hkpt Hfrag
  isplit
  · iintro HmConf %r Hfrag %p %hp
    cases p with
    | none =>
      swp_run 20
      rw [add_to_TLB39_eq]
      iapply swp_bind
      iapply (swp_add_to_TLB_kpt cpu tlb vpn ppn (kLeaf ppn perm a d) addr)
      iframe Htlb
      inext
      iintro Htlb
      swp_run 20
      iapply HΦ $$ HmConf Hctx %r Hfrag %a %d Htlb
    | some p =>
      obtain ⟨a2, d2, rfl⟩ := hp
      swp_run 20
      rw [add_to_TLB39_eq]
      iapply swp_bind
      iapply (swp_add_to_TLB_kpt cpu tlb vpn ppn (kLeaf ppn perm a2 d2) addr)
      iframe Htlb
      inext
      iintro Htlb
      swp_run 20
      iapply HΦ $$ HmConf Hctx %r Hfrag %a2 %d2 Htlb
  · iintro HmConf Hfrag
    unfold P
    iframe Hctx HmConf Hfrag Htlb HΦ

theorem swp_translate_TLB_miss_kpt [CurCtx] (cpu : CPU) (dq : DFrac) (c : MConf) (sie : Bool)
    (hok : SConfPhys (GF := GF) c sie) (hadue : BitVec.extractLsb' 61 1 c.menvcfg = 1#1)
    (t : PTree) (M : RegMapF (BitVec 64)) (tlb : Tlb) (htlb : tlbOk t tlb) (vpn : BitVec 27)
    (acc : MemoryAccessType mem_payload) (hacc : kernelAccess acc) (mxr do_sum : Bool)
    (addr : BitVec 64) (ppn : BitVec 44) (perm : KPerm) (hmaps : t.maps vpn addr ppn perm)
    (hperm : perm.allows acc = true) (u : Unit)
    (r0 : Option Resv) (Φ : Result (BitVec 44 × page_based_mem_type × Unit) (PTW_Error × Unit) → IProp GF) :
    confCells cpu dq Privilege.Supervisor c ∗ kptOn t M ∗ ownCtx cpu curCtx ∗ resvFragAny cpu r0 ∗
    Register.tlb ↦ᵣ[cpu] tlb ∗
    (confCells cpu dq Privilege.Supervisor c -∗ ownCtx cpu curCtx -∗
        ∀ (r : Option Resv), resvFragAny cpu r -∗
        ∀ (tlb' : Tlb), Register.tlb ↦ᵣ[cpu] tlb' -∗ ⌜tlbOk t tlb'⌝ -∗
        Φ (.Ok (ppn, page_based_mem_type.PBMT_PMA, u)))
    ⊢ swp cpu (translate_TLB_miss39 0#16 t.base vpn acc Privilege.Supervisor mxr do_sum u) Φ := by
  iintro ⟨HmConf, #Hkpt, Hctx, Hfrag, Htlb, HΦ⟩
  iapply (swp_translate_TLB_miss_shared cpu dq c sie hok hadue t M tlb vpn acc hacc mxr do_sum
    addr ppn perm hmaps hperm u r0)
  iframe HmConf Hkpt Hctx Hfrag Htlb
  iintro HmConf Hctx %r Hfrag %a %d Htlb
  iapply HΦ $$ HmConf Hctx %r Hfrag %_ Htlb
  obtain ⟨a₀, d₀, hw⟩ := hmaps
  ipureintro; exact tlbOk_write t tlb htlb vpn addr ppn perm a₀ d₀ a d hw

theorem swp_translate_TLB_hit_kpt [CurCtx] (cpu : CPU) (dq : DFrac) (c : MConf) (sie : Bool)
    (hok : SConfPhys (GF := GF) c sie) (hadue : BitVec.extractLsb' 61 1 c.menvcfg = 1#1)
    (t : PTree) (M : RegMapF (BitVec 64)) (tlb : Tlb) (htlb : tlbOk t tlb) (vpn : BitVec 27)
    (acc : MemoryAccessType mem_payload) (hacc : kernelAccess acc) (mxr do_sum : Bool)
    (i : Nat) (ent : TLB_Entry) (hres : lookupRes t tlb vpn (some (i, ent)))
    (huse : update_PTE_Bits (tlb_get_pte 8 ent) acc .S_Stage = Pure.pure none)
    (addr : BitVec 64) (ppn : BitVec 44) (perm : KPerm) (hmaps : t.maps vpn addr ppn perm)
    (hperm : perm.allows acc = true) (u : Unit)
    (r0 : Option Resv) (Φ : Result (BitVec 44 × page_based_mem_type × Unit) (PTW_Error × Unit) → IProp GF) :
    confCells cpu dq Privilege.Supervisor c ∗ kptOn t M ∗ ownCtx cpu curCtx ∗ resvFragAny cpu r0 ∗
    Register.tlb ↦ᵣ[cpu] tlb ∗
    (confCells cpu dq Privilege.Supervisor c -∗ ownCtx cpu curCtx -∗
        ∀ (r : Option Resv), resvFragAny cpu r -∗
        ∀ (tlb' : Tlb), Register.tlb ↦ᵣ[cpu] tlb' -∗ ⌜tlbOk t tlb'⌝ -∗
        Φ (.Ok (ppn, page_based_mem_type.PBMT_PMA, u)))
    ⊢ swp cpu (translate_TLB_hit39 0#16 vpn acc Privilege.Supervisor mxr do_sum u i ent) Φ := by
  iintro ⟨HmConf, #Hkpt, Hctx, Hfrag, Htlb, HΦ⟩
  obtain ⟨rfl, hget, addr₁, ppn₁, perm₁, a, d, a', d', hw, rfl⟩ := hres
  obtain ⟨rfl, rfl, rfl⟩ := PTree.maps_walk_inj t vpn addr addr₁ ppn ppn₁ perm perm₁ a d hmaps hw
  rw [tlb_get_pte_tlbEntryOf] at huse
  iapply (swp_translate_TLB_cached cpu dq c vpn acc hacc mxr do_sum _ addr₁ ppn₁ perm₁ a' d' hperm huse u)
  iframe HmConf
  iintro HmConf
  iapply HΦ $$ HmConf Hctx %r0 Hfrag %tlb Htlb %htlb

theorem swp_translateAddr_kpt [CurCtx] (cpu : CPU) (dq : DFrac) (c : MConf) (sie : Bool) (root : BitVec 44)
    (hok : SConfKpt (GF := GF) c root sie) (t : PTree) (M : RegMapF (BitVec 64)) (hbase : t.base = root)
    (tlb : Tlb) (htlb : tlbOk t tlb) (va : BitVec 64)
    (hcanon : BitVec.signExtend 64 (BitVec.extractLsb' 0 39 va) = va)
    (acc : MemoryAccessType mem_payload) (hacc : kernelAccess acc)
    (addr : BitVec 64) (ppn : BitVec 44) (perm : KPerm) (hmaps : t.maps (vpnOf va) addr ppn perm)
    (hperm : perm.allows acc = true)
    (r0 : Option Resv) (Φ : Result (physaddr × page_based_mem_type × Unit) (ExceptionContext × Unit) → IProp GF) :
    confCells cpu dq Privilege.Supervisor c ∗ kptOn t M ∗ ownCtx cpu curCtx ∗ resvFragAny cpu r0 ∗
    Register.tlb ↦ᵣ[cpu] tlb ∗
    (confCells cpu dq Privilege.Supervisor c -∗ ownCtx cpu curCtx -∗
        ∀ (r : Option Resv), resvFragAny cpu r -∗
        ∀ (tlb' : Tlb), Register.tlb ↦ᵣ[cpu] tlb' -∗ ⌜tlbOk t tlb'⌝ -∗
        Φ (.Ok (physaddr.Physaddr (BitVec.setWidth 64 (ppn ++ BitVec.extractLsb' 0 12 va)),
          page_based_mem_type.PBMT_PMA, ())))
    ⊢ swp cpu (translateAddr (virtaddr.Virtaddr va) acc .Supervisor) Φ := by
  iintro ⟨HmConf, #Hkpt, Hctx, Hfrag, Htlb, HΦ⟩
  conf_cases HmConf
  have hok0 := hok
  obtain ⟨⟨hpmp, hms, hpmm, hlpe⟩, hmode, hasid, hroot, hadue⟩ := hok
  obtain ⟨hSIE, hMPRV, hSXL, hMXR, hTSR, hTVM, hFS, hXS, hVS, hSD, hMPP⟩ := hms
  have hok' : SConfPhys (GF := GF) c sie :=
    ⟨hpmp, ⟨hSIE, hMPRV, hSXL, hMXR, hTSR, hTVM, hFS, hXS, hVS, hSD, hMPP⟩, hpmm, hlpe⟩
  subst hbase
  unfold translateAddr
  rw [is_shadow_stack_access_kernel acc hacc]
  swp_run 40
  conf_intro HmConf
  iapply swp_bind
  iapply (swp_translationMode_kpt cpu dq c sie t.base hok0)
  iframe HmConf
  inext
  iintro HmConf
  conf_cases HmConf
  swp_run 80
  conf_intro HmConf
  iapply swp_bind
  iapply (swp_translationMode_kpt cpu dq c sie t.base hok0)
  iframe HmConf
  inext
  iintro HmConf
  conf_cases HmConf
  swp_run 120
  reduce_closed_widths
  have htr : BitVec.truncate 39 va = BitVec.extractLsb' 0 39 va := by bv_decide
  have hoff : BitVec.extractLsb' 0 12 (BitVec.extractLsb' 0 39 va) = BitVec.extractLsb' 0 12 va := by bv_decide
  simp only [htr, hcanon, beq_self_eq_true, ite_true]
  swp_run 120
  reduce_closed_widths
  have hvpn := extract_vpnOf va
  rw [BitVec.setWidth_eq] at hvpn
  simp only [hvpn, hoff, satp_to_asid_of c.satp hasid, satp_to_ppn_of c.satp t.base hroot]
  conf_intro HmConf
  iapply swp_bind
  iapply (swp_lookup_TLB_kpt cpu t tlb htlb (vpnOf va))
  iframe Htlb
  inext
  iintro Htlb %r %hres
  cases r with
  | none =>
    conf_cases HmConf
    swp_run 60
    conf_intro HmConf
    rw [translate_TLB_miss39_eq]
    iapply swp_bind
    iapply (swp_translate_TLB_miss_kpt cpu dq c sie hok' hadue t M tlb htlb (vpnOf va) acc hacc _ _ addr ppn perm
      hmaps hperm _ r0)
    iframe HmConf Hkpt Hctx Hfrag Htlb
    iintro HmConf Hctx %r Hfrag %tlb' Htlb %htlb'
    swp_run 20
    iapply HΦ $$ HmConf Hctx %r Hfrag %tlb' Htlb
    ipureintro; exact htlb'
  | some ie =>
    obtain ⟨i, ent⟩ := ie
    have hlookup := hres
    obtain ⟨_, _, addr₁, ppn₁, perm₁, _, _, ac, dc, _, hent⟩ := show lookupRes t tlb (vpnOf va) (some (i, ent)) from hres
    have hpl := kernelAccess_plain acc hacc
    have hupd := update_PTE_Bits_pteSetAD (mkPte ppn₁ perm₁.flags) ac dc acc hpl
    change update_PTE_Bits (kLeaf ppn₁ perm₁ ac dc) acc .S_Stage = _ at hupd
    have hpte : tlb_get_pte 8 ent = kLeaf ppn₁ perm₁ ac dc := by
      rw [hent, tlb_get_pte_tlbEntryOf]
    split at hupd
    · simp only [hpte, hupd]
      conf_cases HmConf
      swp_run 60
      conf_intro HmConf
      swp_run 10
      rw [translate_TLB_miss39_eq]
      iapply swp_bind
      iapply (swp_translate_TLB_miss_kpt cpu dq c sie hok' hadue t M tlb htlb (vpnOf va) acc hacc _ _ addr ppn perm
        hmaps hperm _ r0)
      iframe HmConf Hkpt Hctx Hfrag Htlb
      iintro HmConf Hctx %r Hfrag %tlb' Htlb %htlb'
      swp_run 20
      iapply HΦ $$ HmConf Hctx %r Hfrag %tlb' Htlb
      ipureintro; exact htlb'
    · have huse : update_PTE_Bits (tlb_get_pte 8 ent) acc .S_Stage = Pure.pure none := by rw [hpte, hupd]
      simp only [hpte, hupd]
      swp_run 10
      rw [translate_TLB_hit39_eq]
      iapply swp_bind
      iapply (swp_translate_TLB_hit_kpt cpu dq c sie hok' hadue t M tlb htlb (vpnOf va) acc hacc _ _ i ent hlookup huse
        addr ppn perm hmaps hperm _ r0)
      iframe HmConf Hkpt Hctx Hfrag Htlb
      iintro HmConf Hctx %r Hfrag %tlb' Htlb %htlb'
      swp_run 20
      iapply HΦ $$ HmConf Hctx %r Hfrag %tlb' Htlb
      ipureintro; exact htlb'

end MachCSL
