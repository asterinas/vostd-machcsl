import MachCSL.WpKptRead

/-! Connect the generated physical access checks and A/D update to the
Iris rules for reading and conditionally writing a shared leaf. -/
namespace MachCSL

variable [platform : Board] [TorRam]

open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode Std
open Sail
open Sail.ArchSem (FreeM InstructionEffect)
open LeanRV64D LeanRV64D.Functions

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

set_option swp_run.memStop true
/-- Carry the continuation of the checked leaf load up to the update. -/
theorem PagingMode.swp_read_pte_retry (m : PagingMode) [CurCtx] (cpu : CPU) (dq : DFrac) (c : MConf) (sie : Bool)
    (hok : SConfPhys (GF := GF) c sie)
    (pa basis : BitVec 64) (hram : inRam pa 8) (hal : pa.toNat % 8 = 0)
    (t : PTree) (M : RegMapF (BitVec 64)) (hmem : (pa, basis) ∈ t.entries m.rootLevel)
    (P : IProp GF) {X : Type} (f : Result (BitVec (8 * 8)) (physaddr × ExceptionType) → SailM X)
    (Φ : X → IProp GF) :
    confCells cpu dq .Supervisor c ∗ m.kptOn t M ∗ ownCtx cpu curCtx ∗ ▷ P ∗
    □ (∀ w, ⌜pteVariant basis w⌝ -∗ ownCtx cpu curCtx -∗ confCells cpu dq .Supervisor c -∗ P -∗
      swpRetry cpu pa iprop(ownCtx cpu curCtx ∗ confCells cpu dq .Supervisor c ∗ P) (f (.Ok w)) Φ)
    ⊢ swp cpu (read_pte (.Physaddr pa) 8 >>= f) Φ := by
  iintro ⟨HmConf, #Hkpt, Hctx, HP, #Hf⟩
  unfold read_pte mem_read mem_read_priv_meta
  swp_run 20
  unfold checked_mem_read
  checked_mem_S_au_prefix pa 8 hram hal
  conf_intro HmConf
  iapply (m.swp_kpt_read_retry cpu _ pa basis rfl rfl t M hmem iprop(confCells cpu dq .Supervisor c ∗ P))
  iframe Hkpt Hctx
  isplitl [HmConf HP]
  · inext; iframe HmConf HP
  imodintro
  iintro %w %hw Hctx ⟨HmConf, HP⟩
  swp_run 40
  simp only [MemoryOpResult_drop_meta]
  iapply Hf $$ %w %hw Hctx HmConf HP

/-- With ADUE enabled, the generated store is issued only after a successful
supervisor PMP/PMA check. It either updates the invariant or returns all
the caller's resources to the saved read. -/
theorem PagingMode.swp_update_and_write_pte_kpt (m : PagingMode) [CurCtx] (cpu : CPU) (dq : DFrac) (c : MConf) (sie : Bool)
    (hok : SConfPhys (GF := GF) c sie) (hadue : BitVec.extractLsb' 61 1 c.menvcfg = 1#1)
    (t : PTree) (M : RegMapF (BitVec 64)) (addr : BitVec 64)
    (acc : MemoryAccessType mem_payload) (hacc : kernelAccess acc)
    (ppn : BitVec 44) (perm : KPerm) (a d a0 d0 : BitVec 1)
    (hmem : (addr, kLeaf ppn perm a0 d0) ∈ t.entries m.rootLevel) (r : Option Resv)
    (R : IProp GF) (Φ : Result (Option (BitVec 64)) PTW_Error → IProp GF) :
    confCells cpu dq .Supervisor c ∗ m.kptOn t M ∗ resvFragAny cpu r ∗
    ((confCells cpu dq .Supervisor c -∗ ∀ r', resvFragAny cpu r' -∗
        ∀ (p : Option (BitVec 64)), ⌜pteOptVariant ppn perm p⌝ -∗ Φ (.Ok p)) ∧
      (confCells cpu dq .Supervisor c -∗ resvFragAny cpu r -∗ R))
    ⊢ swpRetry cpu addr R (update_and_write_pte (.Physaddr addr) 8 (kLeaf ppn perm a d) acc .S_Stage ()) Φ := by
  iintro ⟨HmConf, #Hkpt, Hfrag, HΦ⟩
  icases m.kptOn_facts t M $$ Hkpt with %hfacts
  obtain ⟨-, -, hents, -⟩ := hfacts
  obtain ⟨hram, hal⟩ := hents _ hmem
  have hpl := kernelAccess_plain acc hacc
  have hupd : ∃ p : Option (BitVec 64), update_PTE_Bits (kLeaf ppn perm a d) acc .S_Stage = Pure.pure p ∧
      pteOptVariant ppn perm p := by
    rw [kLeaf, update_PTE_Bits_pteSetAD _ _ _ _ hpl]
    split
    · exact ⟨_, rfl, _, _, rfl⟩
    · exact ⟨none, rfl, trivial⟩
  obtain ⟨p, hupd, hv⟩ := hupd
  unfold update_and_write_pte
  erw [hupd]
  cases p with
  | none =>
    ihave Hs := BI.and_elim_l $$ HΦ
    swp_run 40
    iapply Hs $$ HmConf %r Hfrag %none %hv
  | some new =>
    obtain ⟨a', d', hn⟩ := hv
    have hvar : pteVariant (kLeaf ppn perm a0 d0) new := by
      rw [hn]
      exact pteVariant_kLeaf _ _ _ _ _ _
    conf_cases HmConf
    obtain ⟨hpmp, hms, hpmm, hlpe⟩ := hok
    have hpma := matching_pma_ram addr 8 hram (by decide) (by decide)
    have halign := is_aligned_paddr_of addr 8 (by decide) hal
    swp_run 100
    iapply swpRetry_prefix
    iapply (hpmp cpu dq addr 8 _ _ (by simp [kernelAccess]) (pmpOk_of_inRam hram))
    iframe
    inext
    iintro Hpmpcfg_n Hpmpaddr_n
    swp_run 80
    conf_intro HmConf
    iapply swpRetry_bind
    iapply (m.swpRetry_pte_cas cpu addr _ t M hmem (kLeaf ppn perm a d) new hal hvar r)
    iframe Hkpt Hfrag
    inext
    isplit
    · ihave Hs := BI.and_elim_l $$ HΦ
      iintro %r' Hfrag
      swp_run 40
      iapply Hs $$ HmConf %r' Hfrag %(some new) %⟨a', d', hn⟩
    · ihave Hr := BI.and_elim_r $$ HΦ
      iintro Hfrag
      iapply Hr $$ HmConf Hfrag

abbrev swp_read_pte_retry [CurCtx] := PagingMode.sv39.swp_read_pte_retry (GF := GF)
abbrev swp_update_and_write_pte_kpt [CurCtx] := PagingMode.sv39.swp_update_and_write_pte_kpt (GF := GF)

end MachCSL
