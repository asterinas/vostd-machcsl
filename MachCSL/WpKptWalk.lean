import MachCSL.WpKptLeaf

/-! Follow the pointer entries down to a level-zero leaf. The leaf
checks retain the restart point until the conditional A/D update. -/
namespace MachCSL

open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode Std
open Sail
open Sail.ArchSem (FreeM InstructionEffect)
open LeanRV64D LeanRV64D.Functions

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-- Descend from an arbitrary subtree of the installed table. Each pointer
read uses the table invariant, while the last read supplies the checkpoint
for a conditional A/D update. A nonempty pointer path consumes a later
before reaching the leaf. Starting directly on the leaf requires P now. -/
private theorem PagingMode.swp_pt_walk_subtree (m : PagingMode) [CurCtx] (cpu : CPU) (dq : DFrac) (c : MConf) (sie : Bool)
    (hok : SConfPhys (GF := GF) c sie) (t : PTree) (M : RegMapF (BitVec 64)) (vpn : BitVec m.vpnBits)
    (acc : MemoryAccessType mem_payload) (hacc : kernelAccess acc) (mxr do_sum : Bool)
    (addr : BitVec 64) (ppn : BitVec 44) (perm : KPerm) (a d : BitVec 1)
    (level : Nat) (sub : PTree) (hwf : sub.wf level)
    (hw : sub.walk level vpn = some (addr, kLeaf ppn perm a d))
    (hsub : ∀ e ∈ sub.entries level, e ∈ t.entries m.rootLevel)
    (hents : ∀ e ∈ t.entries m.rootLevel, inRam e.1 8 ∧ e.1.toNat % 8 = 0)
    (hperm : perm.allows acc = true) (u : Unit)
    (P : IProp GF) {X : Type} (f : Result (PTW_Output m.width × Unit) (PTW_Error × Unit) → SailM X)
    (Φ : X → IProp GF) :
    confCells cpu dq .Supervisor c ∗ m.kptOn t M ∗ ownCtx cpu curCtx ∗ (if level = 0 then P else iprop(▷ P)) ∗
    □ (∀ (a d : BitVec 1), ownCtx cpu curCtx -∗ confCells cpu dq .Supervisor c -∗ P -∗
       swpRetry cpu addr iprop(ownCtx cpu curCtx ∗ confCells cpu dq .Supervisor c ∗ P)
         (f (.Ok (m.kptWalkOut ppn (kLeaf ppn perm a d) addr, u))) Φ)
    ⊢ swp cpu (m.pt_walk vpn acc .Supervisor mxr do_sum sub.base level false u >>= f) Φ := by
  induction level generalizing sub with
  | zero =>
    obtain ⟨haddr, -, -⟩ := PTree.walk_zero_some sub vpn addr _ hwf hw
    have m0 := hsub _ (PTree.walk_mem_entries 0 sub vpn _ _ hw)
    subst haddr
    simp only [ite_true]
    have hread := m.swp_read_pte_retry cpu dq c sie hok (pteAddr sub.base (vpnIdx vpn 0))
      (kLeaf ppn perm a d) (hents _ m0).1 (hents _ m0).2 t M m0 P (X := X)
    cases m
    all_goals
      iintro ⟨HmConf, #Hkpt, Hctx, HP, #Hf⟩
      unfold PagingMode.pt_walk
      rw [Functions.pt_walk]
      simp only [PagingMode.width, Nat.reduceAdd, Functions.pagesize_bits, translate_PTE_addr]
      reduce_closed_widths
      swp_run 40
      reduce_closed_widths
      rw [vpnIdx_zero', pteAddr_add]
      iapply hread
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
        unfold PagingMode.kptWalkOut
        iapply Hf $$ %a' %d' Hctx HmConf HP
  | succ level ih =>
    obtain ⟨child, hk, he, hchild, hw'⟩ := PTree.walk_succ_some level sub vpn addr _ hwf hw
    have hmem := hsub _ (PTree.self_mem_entries (level + 1) sub (vpnIdx vpn (level + 1)))
    rw [he] at hmem
    have hnext := ih child hchild hw' fun e h =>
      hsub e (PTree.kid_mem_entries level sub child _ hk e h)
    have hzero : ∀ b : BitVec 44, BitVec.extractLsb' 54 10 (0#10 +++ b +++ 0#2 +++ 1#8) = 0#10 :=
      fun b => by bv_decide
    have hflags : ∀ b : BitVec 44, BitVec.extractLsb' 0 8 (0#10 +++ b +++ 0#2 +++ 1#8) = ptrFlags :=
      fun b => by unfold ptrFlags; bv_decide
    have hppn : ∀ b : BitVec 44, PPN_of_PTE (0#10 +++ b +++ 0#2 +++ 1#8) = b :=
      fun b => ppn_of_kPtr b
    have hnlp : pte_is_non_leaf (Mk_PTE_Flags ptrFlags) = true := nonLeaf_ptr
    have hAU := m.kpt_readAU (GF := GF) cpu t M _ _ hmem
    have hstep := m.pt_walk_eq vpn acc .Supervisor mxr do_sum child.base level false u
    generalize child.base = next at hmem hAU hnext hstep
    have pos : (level + 1 >b 0) = true := by simp
    have pred : ((↑(level + 1) : Int) - 1).toNat = level := by omega
    simp only [Nat.succ_ne_zero, ite_false]
    cases m
    all_goals
      iintro ⟨HmConf, #Hkpt, Hctx, HP, #Hf⟩
      unfold PagingMode.pt_walk
      rw [Functions.pt_walk]
      simp only [PagingMode.width, Nat.reduceAdd, Functions.pagesize_bits, translate_PTE_addr]
      reduce_closed_widths
      swp_run 40
      reduce_closed_widths
      erw [wpWalkIndex vpn level _ (by simp only [Bool.false_and, Bool.false_eq_true, ite_false]; omega),
        pteAddr_add sub.base (vpnIdx vpn (level + 1))]
      icases hAU $$ [Hkpt Hctx] with ⟨Hctx, %K, %tsl, HK, HAU⟩
      · iframe Hctx; iexact Hkpt
      iapply swp_bind
      iapply (swp_read_pte cpu dq c sie hok (pteAddr sub.base (vpnIdx vpn (level + 1)))
        (hents _ hmem).1 (hents _ hmem).2 K tsl _)
      iframe HmConf HK HAU
      inext
      iintro HmConf %w %hwptr
      have hwptr' : w = kPtr next := by
        rcases hwptr with h | ⟨_, _, _, _, _, _, h1, _⟩
        · exact h
        · exact absurd h1 (kPtr_ne_kLeaf _ _ _ _ _)
      subst hwptr'
      try simp only [ext_of_kPtr, ppn_of_kPtr]
      swp_run 40
      simp only [hflags, hzero, hppn]
      swp_run 20
      iapply swp_bind
      iapply (swp_pte_is_invalid_kPtr cpu dq c next)
      iframe HmConf
      iintro HmConf
      swp_run 40
      simp only [PagingMode.width, Nat.reduceAdd] at hstep
      erw [hstep]
      simp only [pure_bind, escape_ok]
      iapply hnext
      iframe HmConf Hkpt Hctx Hf
      split
      · iexact HP
      · inext; iexact HP

/-- The only checkpoint needed by this S-stage walk is the last implicit
read. Pointer reads use the ordinary shared read rule. -/
theorem PagingMode.swp_pt_walk_kpt_retry (m : PagingMode) [CurCtx] (cpu : CPU) (dq : DFrac) (c : MConf) (sie : Bool)
    (hok : SConfPhys (GF := GF) c sie) (t : PTree) (M : RegMapF (BitVec 64)) (vpn : BitVec m.vpnBits)
    (acc : MemoryAccessType mem_payload) (hacc : kernelAccess acc) (mxr do_sum : Bool)
    (addr : BitVec 64) (ppn : BitVec 44) (perm : KPerm) (hmaps : m.maps t vpn addr ppn perm)
    (hperm : perm.allows acc = true) (u : Unit)
    (P : IProp GF) {X : Type} (f : Result (PTW_Output m.width × Unit) (PTW_Error × Unit) → SailM X)
    (Φ : X → IProp GF) :
    confCells cpu dq .Supervisor c ∗ m.kptOn t M ∗ ownCtx cpu curCtx ∗ ▷ P ∗
    □ (∀ (a d : BitVec 1), ownCtx cpu curCtx -∗ confCells cpu dq .Supervisor c -∗ P -∗
       swpRetry cpu addr iprop(ownCtx cpu curCtx ∗ confCells cpu dq .Supervisor c ∗ P)
         (f (.Ok (m.kptWalkOut ppn (kLeaf ppn perm a d) addr, u))) Φ)
    ⊢ swp cpu (m.pt_walk vpn acc .Supervisor mxr do_sum t.base m.rootLevel false u >>= f) Φ := by
  iintro ⟨HmConf, #Hkpt, Hctx, HP, #Hf⟩
  icases m.kptOn_facts t M $$ Hkpt with %hfacts
  obtain ⟨hwf, -, hents, -⟩ := hfacts
  obtain ⟨a, d, hw⟩ := hmaps
  iapply (m.swp_pt_walk_subtree cpu dq c sie hok t M vpn acc hacc mxr do_sum addr ppn perm a d
    m.rootLevel t hwf hw (fun _ h => h) hents hperm u P)
  rw [ite_eq_right (show m.rootLevel ≠ 0 by cases m <;> decide)]
  iframe HmConf Hkpt Hctx HP Hf

abbrev swp_pt_walk_kpt_retry [CurCtx] := PagingMode.sv39.swp_pt_walk_kpt_retry (GF := GF)

end MachCSL
