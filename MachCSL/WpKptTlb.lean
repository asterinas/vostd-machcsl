/- Supervisor translations on a shared Sv39 tree.  Reads obtain a
variant of the canonical entry from the page-table invariant. -/
import MachCSL.SConfAtDefs
import MachCSL.WpPmpTor
import MachCSL.WpSmodeAuDefs
import MachCSL.ModelFacts

namespace MachCSL

open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode Std
open Sail
open Sail.ArchSem (InstructionEffect)
open LeanRV64D LeanRV64D.Functions

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]

set_option maxHeartbeats 4000000 in
set_option swp_run.memStop true in
/-- The physical read of an entry (`Load PageTableEntry`): the accessor's read. -/
theorem swp_checked_mem_read_pte8_S_au (cpu : CPU) (dq : DFrac) (c : MConf) (sie : Bool)
    (hok : SConfPhys (GF := GF) c sie)
    (pa : BitVec 64) (hram : inRam pa 8) (hal : pa.toNat % 8 = 0) (K : Nat)
    (ts : List (Nat × Agent)) (Ψ : BitVec (8 * 8) → IProp GF)
    (Φ : Result ((BitVec (8 * 8)) × Unit) (physaddr × ExceptionType) → IProp GF) :
    confCells cpu dq Privilege.Supervisor c ∗ viewLb cpu K ∗ readAU cpu pa 8 K ts Ψ ∗
    ▷ (confCells cpu dq Privilege.Supervisor c -∗ ∀ w, Ψ w -∗ Φ (.Ok (w, ())))
    ⊢ swp cpu (checked_mem_read (MemoryAccessType.Load mem_payload.PageTableEntry) page_based_mem_type.PBMT_PMA
        Privilege.Supervisor (physaddr.Physaddr pa) 8 false false false false) Φ := by
  iintro ⟨HmConf, #HK, HAU, HΦ⟩
  unfold checked_mem_read
  checked_mem_S_au_prefix pa 8 hram hal
  iapply swp_bind
  iapply (swp_sail_mem_read_plain_au cpu _ _ _ rfl K ts)
  isplit
  · iexact HK
  iapply readAU_wand cpu pa 8 K ts Ψ $$ HAU
  inext
  iintro %w HΨ
  swp_run 60
  conf_intro HmConf
  iapply HΦ $$ HmConf %w HΨ

set_option maxHeartbeats 4000000 in
set_option swp_run.memStop true in
/-- `read_pte`: the entry at `pa`, through the accessor. -/
theorem swp_read_pte (cpu : CPU) (dq : DFrac) (c : MConf) (sie : Bool)
    (hok : SConfPhys (GF := GF) c sie)
    (pa : BitVec 64) (hram : inRam pa 8) (hal : pa.toNat % 8 = 0) (K : Nat)
    (ts : List (Nat × Agent)) (Ψ : BitVec (8 * 8) → IProp GF)
    (Φ : Result (BitVec (8 * 8)) (physaddr × ExceptionType) → IProp GF) :
    confCells cpu dq Privilege.Supervisor c ∗ viewLb cpu K ∗ readAU cpu pa 8 K ts Ψ ∗
    ▷ (confCells cpu dq Privilege.Supervisor c -∗ ∀ w, Ψ w -∗ Φ (.Ok w))
    ⊢ swp cpu (read_pte (physaddr.Physaddr pa) 8) Φ := by
  iintro ⟨HmConf, #HK, HAU, HΦ⟩
  unfold read_pte mem_read mem_read_priv_meta
  swp_run 20
  iapply swp_bind
  iapply (swp_checked_mem_read_pte8_S_au cpu dq c sie hok pa hram hal K ts Ψ)
  iframe HmConf HAU
  isplit
  · iexact HK
  inext
  iintro HmConf %w HΨ
  swp_run 20
  simp only [MemoryOpResult_drop_meta]
  iapply HΦ $$ HmConf %w HΨ

/-- The accesses a kernel leaf permits: fetch needs `rx`, a store or AMO
needs `rw`, a load either. -/
def KPerm.allows : KPerm → MemoryAccessType mem_payload → Bool
  | .rx, .InstructionFetch () => true
  | _, .Load _ => true
  | .rw, .Store _ => true
  | .rw, .Atomic _ => true
  | _, _ => false

set_option maxHeartbeats 4000000 in
/-- A kernel leaf is a valid entry, at any `A`/`D`.  No Sail step: its flags
refuse every register-reading conjunct (`R = 1`, no PBMT/N/RSW bits), so no
later is available. -/
theorem swpKeep_pte_is_invalid_kLeaf (cpu : CPU) (dq : DFrac) (c : MConf)
    (ppn : BitVec 44) (perm : KPerm) (a d : BitVec 1) (Φ : Bool → IProp GF) :
    confCells cpu dq Privilege.Supervisor c ∗ (confCells cpu dq Privilege.Supervisor c -∗ Φ false)
    ⊢ swpKeep cpu (pte_is_invalid (Mk_PTE_Flags (BitVec.extractLsb' 0 8 (kLeaf ppn perm a d)))
        0#10 .S_Stage) Φ := by
  iintro ⟨HmConf, HΦ⟩
  conf_cases HmConf
  rw [flags_of_kLeaf']
  cases perm <;> rcases bv1_cases a with rfl | rfl <;> rcases bv1_cases d with rfl | rfl
  all_goals
    simp only [KPerm.flags]
    unfold pte_is_invalid
    swp_run 60
    conf_intro HmConf
    iapply HΦ $$ HmConf

theorem swp_pte_is_invalid_kLeaf (cpu : CPU) (dq : DFrac) (c : MConf)
    (ppn : BitVec 44) (perm : KPerm) (a d : BitVec 1) (Φ : Bool → IProp GF) :
    confCells cpu dq Privilege.Supervisor c ∗ (confCells cpu dq Privilege.Supervisor c -∗ Φ false)
    ⊢ swp cpu (pte_is_invalid (Mk_PTE_Flags (BitVec.extractLsb' 0 8 (kLeaf ppn perm a d)))
        0#10 .S_Stage) Φ := by
  iintro H
  iapply swpKeep_swp
  iapply swpKeep_pte_is_invalid_kLeaf cpu dq c ppn perm a d Φ $$ H


set_option maxHeartbeats 4000000 in
/-- A pointer entry is a valid entry (no Sail step, as for a leaf). -/
theorem swp_pte_is_invalid_kPtr (cpu : CPU) (dq : DFrac) (c : MConf)
    (ppn : BitVec 44) (Φ : Bool → IProp GF) :
    confCells cpu dq Privilege.Supervisor c ∗ (confCells cpu dq Privilege.Supervisor c -∗ Φ false)
    ⊢ swp cpu (pte_is_invalid (Mk_PTE_Flags ptrFlags) 0#10 .S_Stage) Φ := by
  iintro ⟨HmConf, HΦ⟩
  conf_cases HmConf
  simp only [ptrFlags]
  unfold pte_is_invalid
  swp_run 60
  conf_intro HmConf
  iapply HΦ $$ HmConf

/-- The permission bits of a kernel leaf's flags do not see `A`/`D`. -/
theorem kLeaf_flags_perm_bits (perm : KPerm) (a d : BitVec 1) :
    let f := Mk_PTE_Flags (_update_PTE_Flags_D (_update_PTE_Flags_A perm.flags a) d)
    _get_PTE_Flags_U f = _get_PTE_Flags_U perm.flags ∧ _get_PTE_Flags_R f = _get_PTE_Flags_R perm.flags ∧
    _get_PTE_Flags_W f = _get_PTE_Flags_W perm.flags ∧ _get_PTE_Flags_X f = _get_PTE_Flags_X perm.flags := by
  cases perm <;> revert a d <;> decide

set_option maxHeartbeats 4000000 in
/-- The permission check passes on a kernel leaf that allows the access, in
supervisor mode, at any `A`/`D`, `MXR` and `SUM`.  The check reads only the
`U`/`R`/`W`/`X` bits, so `A`/`D` are rewritten away first (casing them as
well ran the check four times per access: 3.1 s -> 0.7 s). -/
theorem swpKeep_check_PTE_permission_kLeaf (cpu : CPU) (acc : MemoryAccessType mem_payload)
    (hacc : kernelAccess acc) (mxr do_sum : Bool) (ppn : BitVec 44) (perm : KPerm) (a d : BitVec 1)
    (hperm : perm.allows acc = true) (e : BitVec 10) (u : Unit) (Φ : PTE_Check → IProp GF) :
    Φ (PTE_Check.PTE_Check_Success ()) ⊢
      swpKeep cpu (check_PTE_permission acc Privilege.Supervisor .S_Stage mxr do_sum
        (Mk_PTE_Flags (BitVec.extractLsb' 0 8 (kLeaf ppn perm a d))) e u) Φ := by
  iintro HΦ
  rw [flags_of_kLeaf']
  obtain ⟨hU, hR, hW, hX⟩ := kLeaf_flags_perm_bits perm a d
  unfold check_PTE_permission
  simp only [hU, hR, hW, hX]
  rcases hacc with rfl | rfl | rfl | rfl | rfl | rfl <;> cases perm <;>
    simp only [KPerm.allows, Bool.false_eq_true] at hperm
  all_goals
    simp only [KPerm.flags]
    swp_run 80
    iexact HΦ

theorem swp_check_PTE_permission_kLeaf (cpu : CPU) (acc : MemoryAccessType mem_payload)
    (hacc : kernelAccess acc) (mxr do_sum : Bool) (ppn : BitVec 44) (perm : KPerm) (a d : BitVec 1)
    (hperm : perm.allows acc = true) (e : BitVec 10) (u : Unit) (Φ : PTE_Check → IProp GF) :
    Φ (PTE_Check.PTE_Check_Success ()) ⊢
      swp cpu (check_PTE_permission acc Privilege.Supervisor .S_Stage mxr do_sum
        (Mk_PTE_Flags (BitVec.extractLsb' 0 8 (kLeaf ppn perm a d))) e u) Φ := by
  iintro H
  iapply swpKeep_swp
  iapply swpKeep_check_PTE_permission_kLeaf cpu acc hacc mxr do_sum ppn perm a d hperm e u Φ $$ H

/-- Every kernel access is a plain one for the `A`/`D` update. -/
theorem kernelAccess_plain (acc : MemoryAccessType mem_payload) (hacc : kernelAccess acc) :
    accPlain acc := by
  rcases hacc with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- What the write-back may report: nothing, or some variant of the leaf. -/
def pteOptVariant (ppn : BitVec 44) (perm : KPerm) : Option (BitVec 64) → Prop
  | none => True
  | some p => ∃ a d, p = kLeaf ppn perm a d

/-! ## The walk -/

/-- The entry address in the executor's normal form. -/
theorem pteAddr_setWidth (b : BitVec 44) (i : BitVec 9) :
    BitVec.setWidth 64 (b +++ (i +++ 0#3)) = pteAddr b i := rfl

theorem vpnIdx_two' (vpn : BitVec 27) : BitVec.extractLsb' 18 9 vpn = vpnIdx vpn 2 := rfl
theorem vpnIdx_one' (vpn : BitVec 27) : BitVec.extractLsb' 9 9 vpn = vpnIdx vpn 1 := rfl
theorem vpnIdx_zero' (vpn : BitVec 27) : BitVec.extractLsb' 0 9 vpn = vpnIdx vpn 0 := rfl

/-- `pt_walk` at Sv39 with the root typed plainly. -/
noncomputable def pt_walk39 (vpn : BitVec 27) (acc : MemoryAccessType mem_payload) (priv : Privilege)
    (mxr do_sum : Bool) (base : BitVec 44) (level : Nat) (global : Bool) (u : Unit) :
    SailM (Result (PTW_Output 39 × Unit) (PTW_Error × Unit)) :=
  pt_walk 39 vpn acc priv mxr do_sum base level global .S_Stage u

theorem pt_walk39_eq (vpn : BitVec 27) (acc : MemoryAccessType mem_payload) (priv : Privilege)
    (mxr do_sum : Bool) (base : BitVec 44) (level : Nat) (global : Bool) (u : Unit) :
    pt_walk 39 vpn acc priv mxr do_sum base level global .S_Stage u =
      pt_walk39 vpn acc priv mxr do_sum base level global u := rfl

/-- What the walk reports for a kernel leaf at level 0. -/
def kptWalkOut (ppn : BitVec 44) (pte addr : BitVec 64) : PTW_Output 39 :=
  { ppn := ppn, pte := pte, pteAddr := physaddr.Physaddr addr, level := 0,
    pbmt := page_based_mem_type.PBMT_PMA, global := false }


/-- `add_to_TLB` at Sv39 with the page and entry typed plainly. -/
noncomputable def add_to_TLB39 (asid : BitVec 16) (vpn : BitVec 27) (ppn : BitVec 44) (pte : BitVec 64)
    (pteAddr : physaddr) (level : Nat) (global : Bool) : SailM Unit :=
  add_to_TLB 39 asid 0#14 vpn ppn pte pteAddr .PBMT_PMA level global .S_Stage

theorem add_to_TLB39_eq (asid : BitVec 16) (vpn : BitVec 27) (ppn : BitVec 44) (pte : BitVec 64)
    (pteAddr : physaddr) (level : Nat) (global : Bool) :
    add_to_TLB 39 asid 0#14 vpn ppn pte pteAddr .PBMT_PMA level global .S_Stage = add_to_TLB39 asid vpn ppn pte pteAddr level global :=
  rfl

/-- `tlbEntryOf` in the normal form the executor leaves the record in. -/
theorem tlbEntryOf_mk' (vpn : BitVec 27) (ppn : BitVec 44) (pte addr : BitVec 64) :
    ({ asid := 0#16, global := false, vmid := 0#14, stage := .S_Stage, pbmt := .PBMT_PMA,
       vpn := BitVec.signExtend 47 (vpn &&& ~~~BitVec.setWidth 27 (ones (n := 0))),
       levelMask := BitVec.setWidth 47 (ones (n := 0)),
       ppn := ppn &&& ~~~BitVec.setWidth 44 (ones (n := 0)), pte := pte,
       pteAddr := physaddr.Physaddr addr } : TLB_Entry) = tlbEntryOf 0#16 vpn ppn pte addr := by
  have h27 : (BitVec.setWidth 27 (ones (n := 0)) : BitVec 27) = 0#27 := by decide
  have h44 : (BitVec.setWidth 44 (ones (n := 0)) : BitVec 44) = 0#44 := by decide
  have h47 : (BitVec.setWidth 47 (ones (n := 0)) : BitVec 47) = 0#47 := by decide
  rw [h27, h44, h47, and_not_zero_27, and_not_zero_44]
  rfl

/-- The hash in the normal form the executor leaves. -/
theorem tlbHash_norm (vpn : BitVec 27) : (BitVec.extractLsb' 0 6 vpn).toNat = tlbHash vpn := rfl

/-- A slot of the `tlb` register, with the model's `!` indexing. -/
theorem tlb_get! (tlb : Tlb) (i : Nat) (h : i < 2 ^ 6) : tlb[i]! = tlb[i] := by
  exact getElem!_pos tlb i h

/-- What a lookup can answer on a TLB sound for `t`: a miss, or the slot's
entry, which caches a walk of `t` for this very `vpn`. -/
def lookupRes (t : PTree) (tlb : Tlb) (vpn : BitVec 27) : Option (Nat × TLB_Entry) → Prop
  | none => True
  | some (i, ent) => i = tlbHash vpn ∧ tlb[tlbHash vpn]'(tlbHash_lt vpn) = some ent ∧
      ∃ (addr : BitVec 64) (ppn : BitVec 44) (perm : KPerm) (a d a' d' : BitVec 1),
        t.walk 2 vpn = some (addr, kLeaf ppn perm a d) ∧
        ent = tlbEntryOf 0#16 vpn ppn (kLeaf ppn perm a' d') addr

set_option maxHeartbeats 4000000 in
/-- The lookup, at ASID 0. -/
theorem swp_lookup_TLB_kpt (cpu : CPU) (t : PTree) (tlb : Tlb) (htlb : tlbOk t tlb) (vpn : BitVec 27)
    (Φ : Option (Nat × TLB_Entry) → IProp GF) :
    Register.tlb ↦ᵣ[cpu] tlb ∗
    ▷ (Register.tlb ↦ᵣ[cpu] tlb -∗ ∀ r, ⌜lookupRes t tlb vpn r⌝ -∗ Φ r)
    ⊢ swp cpu (lookup_TLB 39 0#16 0#14 vpn .S_Stage) Φ := by
  iintro ⟨Htlb, HΦ⟩
  unfold lookup_TLB
  swp_run 20
  rw [BitVec.xor_zero, tlbHash_norm, tlb_get! tlb (tlbHash vpn) (tlbHash_lt vpn)]
  cases hget : tlb[tlbHash vpn]'(tlbHash_lt vpn) with
  | none =>
    swp_run 20
    iapply HΦ $$ Htlb %none
    ipureintro; trivial
  | some ent =>
    obtain ⟨vpn₁, addr, ppn, perm, a, d, a', d', hh, hw, rfl⟩ := htlb (tlbHash vpn) (tlbHash_lt vpn) ent hget
    have hm : match_TLB_Entry (tlbEntryOf 0#16 vpn₁ ppn (kLeaf ppn perm a' d') addr) 0#16 0#14
        (BitVec.signExtend 47 vpn) .S_Stage = decide (vpn = vpn₁) := match_tlbEntryOf vpn₁ vpn ppn _ addr
    by_cases heq : vpn = vpn₁
    · subst heq
      have hd : decide (vpn = vpn) = true := by simp
      swp_run 20
      iapply HΦ $$ Htlb %(some (tlbHash vpn, tlbEntryOf 0#16 vpn ppn (kLeaf ppn perm a' d') addr))
      ipureintro
      exact ⟨rfl, hget, addr, ppn, perm, a, d, a', d', hw, rfl⟩
    · have hd : decide (vpn = vpn₁) = false := by simp [heq]
      swp_run 20
      iapply HΦ $$ Htlb %none
      ipureintro; trivial

set_option maxHeartbeats 4000000 in
/-- Caching a level-0 walk at ASID 0, not global. -/
theorem swp_add_to_TLB_kpt (cpu : CPU) (tlb : Tlb) (vpn : BitVec 27) (ppn : BitVec 44)
    (pte addr : BitVec 64) (Φ : Unit → IProp GF) :
    Register.tlb ↦ᵣ[cpu] tlb ∗
    ▷ (Register.tlb ↦ᵣ[cpu] (vectorUpdate tlb (tlbHash vpn) (some (tlbEntryOf 0#16 vpn ppn pte addr))) -∗ Φ ())
    ⊢ swp cpu (add_to_TLB39 0#16 vpn ppn pte (physaddr.Physaddr addr) 0 false) Φ := by
  iintro ⟨Htlb, HΦ⟩
  unfold add_to_TLB39 add_to_TLB
  rw [tlbHash_eq]
  swp_run 40
  reduce_closed_widths
  rw [tlbEntryOf_mk']
  unfold tlb_add_callback
  iapply HΦ $$ Htlb

/-! ## The configuration at the kernel page table -/

-- `SConfKpt` lives in `MachCSL.SConfAtDefs`.

/-! ## Translation at the kernel page table -/

/-- The Sv39 translation functions with their pages and entries typed plainly. -/
noncomputable def translate_TLB_hit39 (asid : BitVec 16) (vpn : BitVec 27) (acc : MemoryAccessType mem_payload)
    (priv : Privilege) (mxr do_sum : Bool) (u : Unit) (i : Nat) (ent : TLB_Entry) :
    SailM (Result (BitVec 44 × page_based_mem_type × Unit) (PTW_Error × Unit)) :=
  translate_TLB_hit 39 asid 0#14 vpn acc priv mxr do_sum i ent .S_Stage u

theorem translate_TLB_hit39_eq (asid : BitVec 16) (vpn : BitVec 27) (acc : MemoryAccessType mem_payload)
    (priv : Privilege) (mxr do_sum : Bool) (u : Unit) (i : Nat) (ent : TLB_Entry) :
    translate_TLB_hit 39 asid 0#14 vpn acc priv mxr do_sum i ent .S_Stage u =
      translate_TLB_hit39 asid vpn acc priv mxr do_sum u i ent := rfl

noncomputable def translate_TLB_miss39 (asid : BitVec 16) (base : BitVec 44) (vpn : BitVec 27)
    (acc : MemoryAccessType mem_payload) (priv : Privilege) (mxr do_sum : Bool) (u : Unit) :
    SailM (Result (BitVec 44 × page_based_mem_type × Unit) (PTW_Error × Unit)) :=
  translate_TLB_miss 39 asid 0#14 base vpn acc priv mxr do_sum .S_Stage u

theorem translate_TLB_miss39_eq (asid : BitVec 16) (base : BitVec 44) (vpn : BitVec 27)
    (acc : MemoryAccessType mem_payload) (priv : Privilege) (mxr do_sum : Bool) (u : Unit) :
    translate_TLB_miss 39 asid 0#14 base vpn acc priv mxr do_sum .S_Stage u =
      translate_TLB_miss39 asid base vpn acc priv mxr do_sum u := rfl

noncomputable def translate39 (asid : BitVec 16) (base : BitVec 44) (vpn : BitVec 27)
    (acc : MemoryAccessType mem_payload) (priv : Privilege) (mxr do_sum : Bool) (u : Unit) :
    SailM (Result (BitVec 44 × page_based_mem_type × Unit) (PTW_Error × Unit)) :=
  translate 39 asid 0#14 base vpn acc priv mxr do_sum .S_Stage u

/-- The memory type a cached kernel leaf reports. -/
theorem tlb_get_pbmt_kLeaf (asid : BitVec 16) (vpn : BitVec 27) (ppn ppn' : BitVec 44) (perm : KPerm)
    (a d : BitVec 1) (addr : BitVec 64) :
    tlb_get_pbmt (tlbEntryOf asid vpn ppn (kLeaf ppn' perm a d) addr) = page_based_mem_type.PBMT_PMA := rfl

/-- The walk determines the page: two walks of the same `vpn` agree. -/
theorem PTree.maps_walk_inj (t : PTree) (vpn : BitVec 27) (addr addr₁ : BitVec 64) (ppn ppn₁ : BitVec 44)
    (perm perm₁ : KPerm) (a d : BitVec 1) (hmaps : t.maps vpn addr ppn perm)
    (hw : t.walk 2 vpn = some (addr₁, kLeaf ppn₁ perm₁ a d)) : addr₁ = addr ∧ ppn₁ = ppn ∧ perm₁ = perm := by
  obtain ⟨a₀, d₀, hw₀⟩ := hmaps
  rw [hw, Option.some.injEq, Prod.mk.injEq] at hw₀
  obtain ⟨h1, h2⟩ := hw₀
  obtain ⟨h3, h4⟩ := kLeaf_inj h2
  exact ⟨h1, h3, h4⟩

/-- The page number of a canonical Sv39 address, as the executor spells it. -/
theorem extract_vpnOf (va : BitVec 64) :
    BitVec.setWidth 27 (BitVec.extractLsb' Functions.pagesize_bits 27 (BitVec.extractLsb' 0 39 va)) = vpnOf va := by
  unfold vpnOf Functions.pagesize_bits
  rw [BitVec.setWidth_eq]
  bv_decide

/-- The ASID and root of an Sv39 `satp`. -/
theorem satp_to_asid_of (s : BitVec 64) (h : BitVec.extractLsb' 44 16 s = 0#16) : _get_Satp64_Asid (Mk_Satp64 s) = 0#16 := by
  exact h

theorem satp_to_ppn_of (s : BitVec 64) (root : BitVec 44) (h : BitVec.extractLsb' 0 44 s = root) :
    _get_Satp64_PPN (Mk_Satp64 s) = root := by
  exact h

set_option maxHeartbeats 4000000 in
/-- The translation mode in supervisor mode at the kernel page table: Sv39. -/
theorem swp_translationMode_kpt (cpu : CPU) (dq : DFrac) (c : MConf) (sie : Bool) (root : BitVec 44)
    (hok : SConfKpt (GF := GF) c root sie) (Φ : SATPMode → IProp GF) :
    confCells cpu dq Privilege.Supervisor c ∗ ▷ (confCells cpu dq Privilege.Supervisor c -∗ Φ SATPMode.Sv39)
    ⊢ swp cpu (LeanRV64D.Functions.satp_mode Privilege.Supervisor) Φ := by
  iintro ⟨HmConf, HΦ⟩
  obtain ⟨⟨hpmp, hms, hpmm, hlpe⟩, hmode, hasid, hroot, hadue⟩ := hok
  obtain ⟨hSIE, hMPRV, hSXL, hMXR, hTSR, hTVM, hFS, hXS, hVS, hSD, hMPP⟩ := hms
  conf_cases HmConf
  unfold LeanRV64D.Functions.satp_mode
  swp_run 80
  conf_intro HmConf
  iapply HΦ $$ HmConf


end MachCSL
