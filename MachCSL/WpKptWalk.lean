import MachCSL.WpKptLeaf

/-! Follow both pointer entries and prove the level-zero walk. The leaf
checks retain the restart point until the conditional A/D update. -/
namespace MachCSL

open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode Std
open Sail
open Sail.ArchSem (FreeM InstructionEffect)
open LeanRV64D LeanRV64D.Functions

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-- The only checkpoint needed by this S-stage walk is the last implicit
read. Pointer reads use the ordinary shared read rule. -/
theorem swp_pt_walk_kpt_retry [CurCtx] (cpu : CPU) (dq : DFrac) (c : MConf) (sie : Bool)
    (hok : SConfPhys (GF := GF) c sie) (t : PTree) (M : RegMapF (BitVec 64)) (vpn : BitVec 27)
    (acc : MemoryAccessType mem_payload) (hacc : kernelAccess acc) (mxr do_sum : Bool)
    (addr : BitVec 64) (ppn : BitVec 44) (perm : KPerm) (hmaps : t.maps vpn addr ppn perm)
    (hperm : perm.allows acc = true) (u : Unit)
    (P : IProp GF) {X : Type} (f : Result (PTW_Output 39 × Unit) (PTW_Error × Unit) → SailM X)
    (Φ : X → IProp GF) :
    confCells cpu dq .Supervisor c ∗ kptOn t M ∗ ownCtx cpu curCtx ∗ ▷ P ∗
    □ (∀ (a d : BitVec 1), ownCtx cpu curCtx -∗ confCells cpu dq .Supervisor c -∗ P -∗
       swpRetry cpu addr iprop(ownCtx cpu curCtx ∗ confCells cpu dq .Supervisor c ∗ P)
         (f (.Ok (kptWalkOut ppn (kLeaf ppn perm a d) addr, u))) Φ)
    ⊢ swp cpu (pt_walk39 vpn acc .Supervisor mxr do_sum t.base 2 false u >>= f) Φ := by
  iintro ⟨HmConf, #Hkpt, Hctx, HP, #Hf⟩
  have hzero : ∀ b : BitVec 44, BitVec.extractLsb' 54 10 (0#10 +++ b +++ 0#2 +++ 1#8) = 0#10 :=
    fun b => by bv_decide
  have hflags : ∀ b : BitVec 44, BitVec.extractLsb' 0 8 (0#10 +++ b +++ 0#2 +++ 1#8) = ptrFlags :=
    fun b => by unfold ptrFlags; bv_decide
  have hppn : ∀ b : BitVec 44, PPN_of_PTE (0#10 +++ b +++ 0#2 +++ 1#8) = b :=
    fun b => ppn_of_kPtr b
  unfold pt_walk39
  icases kptOn_facts t M $$ Hkpt with %hfacts
  obtain ⟨hwf, -, hents, -⟩ := hfacts
  obtain ⟨a, d, hw⟩ := hmaps
  obtain ⟨b1, b0, m2, m1, haddr, m0, -⟩ := PTree.walk_levels t vpn addr _ hwf hw
  have hnlp : pte_is_non_leaf (Mk_PTE_Flags ptrFlags) = true := nonLeaf_ptr
  -- level 2
  rw [pt_walk]
  simp only [Functions.pagesize_bits, translate_PTE_addr]
  reduce_closed_widths
  swp_run 40
  reduce_closed_widths
  rw [vpnIdx_two']; rw [pteAddr_add]
  icases kpt_readAU cpu t M _ _ m2 $$ [Hkpt Hctx] with ⟨Hctx, %K, %tsl, HK, HAU⟩
  · iframe Hctx; iexact Hkpt
  iapply swp_bind
  iapply (swp_read_pte cpu dq c sie hok (pteAddr t.base (vpnIdx vpn 2)) (hents _ m2).1 (hents _ m2).2 K tsl _)
  iframe HmConf HK HAU
  inext
  iintro HmConf %w %hw2
  have hw2' : w = kPtr b1 := by
    rcases hw2 with h | ⟨_, _, _, _, _, _, h1, _⟩
    · exact h
    · exact absurd h1 (kPtr_ne_kLeaf _ _ _ _ _)
  subst hw2'
  try simp only [ext_of_kPtr, ppn_of_kPtr]
  swp_run 40
  simp only [flags_of_kPtr']
  swp_run 20
  iapply swp_bind
  iapply (swp_pte_is_invalid_kPtr cpu dq c b1)
  iframe HmConf
  iintro HmConf
  swp_run 40
  -- level 1
  rw [pt_walk]
  simp only [Functions.pagesize_bits, translate_PTE_addr]
  reduce_closed_widths
  swp_run 40
  reduce_closed_widths
  rw [vpnIdx_one']; rw [pteAddr_add]
  icases kpt_readAU cpu t M _ _ m1 $$ [Hkpt Hctx] with ⟨Hctx, %K1, %tsl1, HK, HAU⟩
  · iframe Hctx; iexact Hkpt
  iapply swp_bind
  iapply (swp_read_pte cpu dq c sie hok (pteAddr b1 (vpnIdx vpn 1)) (hents _ m1).1 (hents _ m1).2 K1 tsl1 _)
  iframe HmConf HK HAU
  inext
  iintro HmConf %w %hw1
  have hw1' : w = kPtr b0 := by
    rcases hw1 with h | ⟨_, _, _, _, _, _, h1, _⟩
    · exact h
    · exact absurd h1 (kPtr_ne_kLeaf _ _ _ _ _)
  subst hw1'
  try simp only [ext_of_kPtr, ppn_of_kPtr]
  swp_run 40
  simp only [hflags, hzero, hppn]
  swp_run 20
  iapply swp_bind
  iapply (swp_pte_is_invalid_kPtr cpu dq c b0)
  iframe HmConf
  iintro HmConf
  swp_run 40
  -- level 0
  rw [pt_walk]
  simp only [Functions.pagesize_bits, translate_PTE_addr]
  reduce_closed_widths
  swp_run 40
  reduce_closed_widths
  rw [vpnIdx_zero']; rw [pteAddr_add]
  subst haddr
  iapply (swp_read_pte_retry cpu dq c sie hok (pteAddr b0 (vpnIdx vpn 0)) (kLeaf ppn perm a d) (hents _ m0).1 (hents _ m0).2 t M m0 P)
  iframe HmConf Hkpt Hctx HP
  imodintro
  iintro %w %hw0 Hctx HmConf HP
  obtain ⟨a', d', rfl⟩ := pteVariant_of_kLeaf ppn perm a d hw0
  have hnl : pte_is_non_leaf (Mk_PTE_Flags (BitVec.extractLsb' 0 8 (kLeaf ppn perm a' d'))) = false := by
    rw [flags_of_kLeaf']; exact nonLeaf_kLeaf perm a' d'
  have hG : _get_PTE_Flags_G (Mk_PTE_Flags (BitVec.extractLsb' 0 8 (kLeaf ppn perm a' d'))) = 0#1 := by
    rw [flags_of_kLeaf']; exact (kLeaf_flag_bits perm a' d').2.2.1
  sail_norm
  try simp only [ext_of_kLeaf, ppn_of_kLeaf]
  swp_run 40
  try simp only [ext_of_kLeaf, ppn_of_kLeaf]
  swp_run 20
  iapply swpRetry_prefix
  iapply (swpKeep_pte_is_invalid_kLeaf cpu dq c ppn perm a' d')
  iframe HmConf
  iintro HmConf
  swp_run 40
  iapply swpRetry_prefix
  iapply (swpKeep_check_PTE_permission_kLeaf cpu acc hacc mxr do_sum ppn perm a' d' hperm)
  conf_cases HmConf
  swp_run 40
  conf_intro HmConf
  have hp : BitVec.setWidth 44 (BitVec.setWidth 45 ppn) = ppn := by bv_decide
  have hb : page_based_mem_type_forwards (_get_PTE_Ext_PBMT 0#10) = pure .PBMT_PMA := rfl
  simp only [hp, hb]
  by_cases h : (BitVec.extractLsb' 62 1 c.menvcfg == 0#1) = true
  all_goals
    simp only [h, ite_true]
    swp_run 10
    unfold kptWalkOut
    iapply Hf $$ %a' %d' Hctx HmConf HP

end MachCSL
