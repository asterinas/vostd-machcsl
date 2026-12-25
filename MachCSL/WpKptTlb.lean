/- Supervisor translations on a shared RV64 tree.  Reads obtain a
variant of the canonical entry from the page-table invariant. -/
import MachCSL.WpPaging
import MachCSL.SConfAtDefs
import MachCSL.WpPmpTor
import MachCSL.WpSmodeAuDefs
import MachCSL.ModelFacts

namespace MachCSL

variable [platform : Board] [TorRam]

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

variable {n : Nat}

/-- Sail computes the subrange length from the level. Once reduced to
nine bits, this is exactly the pointer offset used by the pure walk. -/
theorem wpWalkIndex (vpn : BitVec n) (lvl len : Nat) (h : len = 9) :
    BitVec.setWidth 56 (BitVec.extractLsb' ((lvl + 1) * 9) len vpn +++ 0#3) =
      BitVec.setWidth 56 (vpnIdx vpn (lvl + 1) +++ 0#3) := by
  subst len
  rfl

theorem vpnIdx_four' (vpn : BitVec n) : BitVec.extractLsb' 36 9 vpn = vpnIdx vpn 4 := rfl
theorem vpnIdx_three' (vpn : BitVec n) : BitVec.extractLsb' 27 9 vpn = vpnIdx vpn 3 := rfl
theorem vpnIdx_two' (vpn : BitVec n) : BitVec.extractLsb' 18 9 vpn = vpnIdx vpn 2 := rfl
theorem vpnIdx_one' (vpn : BitVec n) : BitVec.extractLsb' 9 9 vpn = vpnIdx vpn 1 := rfl
theorem vpnIdx_zero' (vpn : BitVec n) : BitVec.extractLsb' 0 9 vpn = vpnIdx vpn 0 := rfl

/-- `tlbEntryOf` in the normal form the executor leaves the record in. -/
theorem tlbEntryOf_mk' (vpn : BitVec n) (ppn : BitVec 44) (pte addr : BitVec 64) :
    ({ asid := 0#16, global := false, vmid := 0#14, stage := .S_Stage, pbmt := .PBMT_PMA,
       vpn := BitVec.signExtend 47 (vpn &&& ~~~BitVec.setWidth n (ones (n := 0))),
       levelMask := BitVec.setWidth 47 (ones (n := 0)),
       ppn := ppn &&& ~~~BitVec.setWidth 44 (ones (n := 0)), pte := pte,
       pteAddr := physaddr.Physaddr addr } : TLB_Entry) = tlbEntryOf 0#16 vpn ppn pte addr := by
  have hn : BitVec.setWidth n (ones (n := 0)) = 0#n := by
    rw [show ones (n := 0) = 0#0 by decide, BitVec.setWidth_zero]
  have hv : vpn &&& ~~~(0#n) = vpn := by simp
  have h44 : (BitVec.setWidth 44 (ones (n := 0)) : BitVec 44) = 0#44 := by decide
  have h47 : (BitVec.setWidth 47 (ones (n := 0)) : BitVec 47) = 0#47 := by decide
  rw [hn, h44, h47, hv, and_not_zero_44]
  rfl

/-- The hash in the normal form the executor leaves. -/
theorem tlbHash_norm (vpn : BitVec n) : (BitVec.extractLsb' 0 6 vpn).toNat = tlbHash vpn := rfl

/-- A slot of the `tlb` register, with the model's `!` indexing. -/
theorem tlb_get! (tlb : Tlb) (i : Nat) (h : i < 2 ^ 6) : tlb[i]! = tlb[i] := by
  exact getElem!_pos tlb i h

/-- What a lookup answers, knowing nothing of where the entries came from: a
miss, or the slot's entry, which MATCHES the page. -/
def lookupHit (tlb : Tlb) (vpn : BitVec n) : Option (Nat × TLB_Entry) → Prop
  | none => True
  | some (i, ent) => i = tlbHash vpn ∧ tlb[tlbHash vpn]'(tlbHash_lt vpn) = some ent ∧
      match_TLB_Entry ent 0#16 0#14 (BitVec.signExtend 47 vpn) .S_Stage = true

set_option maxHeartbeats 4000000 in
/-- The lookup at ASID 0, on any TLB. -/
theorem PagingMode.swp_lookup_TLB_gen (m : PagingMode) (cpu : CPU) (tlb : Tlb) (vpn : BitVec m.vpnBits)
    (Φ : Option (Nat × TLB_Entry) → IProp GF) :
    Register.tlb ↦ᵣ[cpu] tlb ∗
    ▷ (Register.tlb ↦ᵣ[cpu] tlb -∗ ∀ r, ⌜lookupHit tlb vpn r⌝ -∗ Φ r)
    ⊢ swp cpu (lookup_TLB m.width 0#16 0#14 vpn .S_Stage) Φ := by
  iintro ⟨Htlb, HΦ⟩
  unfold lookup_TLB
  cases m
  all_goals
    swp_run 20
    erw [BitVec.xor_zero, tlbHash_norm, tlb_get! tlb (tlbHash vpn) (tlbHash_lt vpn)]
    cases hget : tlb[tlbHash vpn]'(tlbHash_lt vpn) with
    | none =>
      swp_run 20
      iapply HΦ $$ Htlb %none
      ipureintro; trivial
    | some ent =>
      by_cases hm : match_TLB_Entry ent 0#16 0#14 (BitVec.signExtend 47 vpn) .S_Stage = true
      · swp_run 20
        iapply HΦ $$ Htlb %(some (tlbHash vpn, ent))
        ipureintro
        exact ⟨rfl, hget, hm⟩
      · have hm' : match_TLB_Entry ent 0#16 0#14 (BitVec.signExtend 47 vpn) .S_Stage = false := by simpa using hm
        swp_run 20
        iapply HΦ $$ Htlb %none
        ipureintro; trivial

/-- What a lookup can answer on a TLB sound for `t`: a miss, or the slot's
entry, which caches a walk of `t` for this very `vpn`. -/
def PagingMode.lookupRes (m : PagingMode) (t : PTree) (tlb : Tlb) (vpn : BitVec m.vpnBits) : Option (Nat × TLB_Entry) → Prop
  | none => True
  | some (i, ent) => i = tlbHash vpn ∧ tlb[tlbHash vpn]'(tlbHash_lt vpn) = some ent ∧
      ∃ (addr : BitVec 64) (ppn : BitVec 44) (perm : KPerm) (a d a' d' : BitVec 1),
        t.walk m.rootLevel vpn = some (addr, kLeaf ppn perm a d) ∧
        ent = tlbEntryOf 0#16 vpn ppn (kLeaf ppn perm a' d') addr

theorem PagingMode.lookupRes_of_hit (m : PagingMode) (t : PTree) (tlb : Tlb)
    (htlb : m.tlbOk t tlb) (vpn : BitVec m.vpnBits) (r : Option (Nat × TLB_Entry))
    (hr : lookupHit tlb vpn r) : m.lookupRes t tlb vpn r := by
  rcases r with _ | ⟨i, ent⟩
  · trivial
  obtain ⟨hi, hget, hm⟩ := hr
  obtain ⟨vpn₁, addr, ppn, perm, a, d, a', d', _, hw, rfl⟩ :=
    htlb (tlbHash vpn) (tlbHash_lt vpn) ent hget
  have hv : vpn = vpn₁ := of_decide_eq_true ((m.match_tlbEntryOf vpn₁ vpn ppn _ addr).symm.trans hm)
  subst vpn₁
  exact ⟨hi, hget, addr, ppn, perm, a, d, a', d', hw, rfl⟩

/-- The lookup, at ASID 0. -/
theorem PagingMode.swp_lookup_TLB_kpt (m : PagingMode) (cpu : CPU) (t : PTree) (tlb : Tlb) (htlb : m.tlbOk t tlb) (vpn : BitVec m.vpnBits)
    (Φ : Option (Nat × TLB_Entry) → IProp GF) :
    Register.tlb ↦ᵣ[cpu] tlb ∗
    ▷ (Register.tlb ↦ᵣ[cpu] tlb -∗ ∀ r, ⌜m.lookupRes t tlb vpn r⌝ -∗ Φ r)
    ⊢ swp cpu (lookup_TLB m.width 0#16 0#14 vpn .S_Stage) Φ := by
  iintro ⟨Htlb, HΦ⟩
  iapply (m.swp_lookup_TLB_gen cpu tlb vpn)
  iframe Htlb
  inext
  iintro Htlb %r %hr
  iapply HΦ $$ Htlb %r %(m.lookupRes_of_hit t tlb htlb vpn r hr)

set_option maxHeartbeats 4000000 in
/-- Caching a level-0 walk at ASID 0, not global. -/
theorem PagingMode.swp_add_to_TLB_kpt (m : PagingMode) (cpu : CPU) (tlb : Tlb) (vpn : BitVec m.vpnBits) (ppn : BitVec 44)
    (pte addr : BitVec 64) (Φ : Unit → IProp GF) :
    Register.tlb ↦ᵣ[cpu] tlb ∗
    ▷ (Register.tlb ↦ᵣ[cpu] (vectorUpdate tlb (tlbHash vpn) (some (tlbEntryOf 0#16 vpn ppn pte addr))) -∗ Φ ())
    ⊢ swp cpu (m.add_to_TLB 0#16 vpn ppn pte (physaddr.Physaddr addr) 0 false) Φ := by
  iintro ⟨Htlb, HΦ⟩
  unfold PagingMode.add_to_TLB Functions.add_to_TLB
  rw [m.tlbHash_eq]
  cases m
  all_goals
    swp_run 40
    reduce_closed_widths
    erw [tlbEntryOf_mk' vpn]
    unfold tlb_add_callback
    iapply HΦ $$ Htlb

/-- The memory type a cached kernel leaf reports. -/
theorem tlb_get_pbmt_kLeaf (asid : BitVec 16) (vpn : BitVec n) (ppn ppn' : BitVec 44) (perm : KPerm)
    (a d : BitVec 1) (addr : BitVec 64) :
    tlb_get_pbmt (tlbEntryOf asid vpn ppn (kLeaf ppn' perm a d) addr) = page_based_mem_type.PBMT_PMA := rfl

/-- The walk determines the page: two walks of the same `vpn` agree. -/
theorem PagingMode.maps_walk_inj (m : PagingMode) (t : PTree) (vpn : BitVec m.vpnBits) (addr addr₁ : BitVec 64) (ppn ppn₁ : BitVec 44)
    (perm perm₁ : KPerm) (a d : BitVec 1) (hmaps : m.maps t vpn addr ppn perm)
    (hw : t.walk m.rootLevel vpn = some (addr₁, kLeaf ppn₁ perm₁ a d)) : addr₁ = addr ∧ ppn₁ = ppn ∧ perm₁ = perm := by
  obtain ⟨a₀, d₀, hw₀⟩ := hmaps
  rw [hw, Option.some.injEq, Prod.mk.injEq] at hw₀
  obtain ⟨h1, h2⟩ := hw₀
  obtain ⟨h3, h4⟩ := kLeaf_inj h2
  exact ⟨h1, h3, h4⟩

/-- The ASID and root of an RV64 `satp`. -/
theorem satp_to_asid_of (s : BitVec 64) (h : BitVec.extractLsb' 44 16 s = 0#16) : _get_Satp64_Asid (Mk_Satp64 s) = 0#16 := by
  exact h

theorem satp_to_ppn_of (s : BitVec 64) (root : BitVec 44) (h : BitVec.extractLsb' 0 44 s = root) :
    _get_Satp64_PPN (Mk_Satp64 s) = root := by
  exact h

set_option maxHeartbeats 4000000 in
/-- The translation mode in supervisor mode at the kernel page table. -/
theorem PagingMode.swp_translationMode_kpt (m : PagingMode) (cpu : CPU) (dq : DFrac) (c : MConf) (sie : Bool) (root : BitVec 44)
    (hok : m.SConfKpt (GF := GF) c root sie) (Φ : SATPMode → IProp GF) :
    confCells cpu dq Privilege.Supervisor c ∗ ▷ (confCells cpu dq Privilege.Supervisor c -∗ Φ m.satpMode)
    ⊢ swp cpu (LeanRV64D.Functions.satp_mode Privilege.Supervisor) Φ := by
  iintro ⟨HmConf, HΦ⟩
  obtain ⟨⟨hpmp, hms, hpmm, hlpe⟩, hmode, hasid, hroot, hadue⟩ := hok
  obtain ⟨hSIE, hMPRV, hSXL, hMXR, hTSR, hTVM, hFS, hXS, hVS, hSD, hMPP⟩ := hms
  conf_cases HmConf
  unfold LeanRV64D.Functions.satp_mode
  cases m <;> simp only [PagingMode.satpCode] at hmode
  all_goals
    simp only [PagingMode.satpMode]
    swp_run 80
    conf_intro HmConf
    iapply HΦ $$ HmConf

set_option maxHeartbeats 4000000 in
theorem PagingMode.swp_translate_TLB_cached (m : PagingMode) (cpu : CPU) (dq : DFrac) (c : MConf)
    (vpn : BitVec m.vpnBits) (acc : MemoryAccessType mem_payload) (hacc : kernelAccess acc)
    (mxr do_sum : Bool) (i : Nat) (addr : BitVec 64) (ppn : BitVec 44) (perm : KPerm)
    (a d : BitVec 1) (hperm : perm.allows acc = true)
    (huse : update_PTE_Bits (kLeaf ppn perm a d) acc .S_Stage = Pure.pure none) (u : Unit)
    (Φ : Result (BitVec 44 × page_based_mem_type × Unit) (PTW_Error × Unit) → IProp GF) :
    confCells cpu dq .Supervisor c ∗
    (confCells cpu dq .Supervisor c -∗ Φ (.Ok (ppn, .PBMT_PMA, u)))
    ⊢ swp cpu (m.translate_TLB_hit 0#16 vpn acc .Supervisor mxr do_sum u i
        (tlbEntryOf 0#16 vpn ppn (kLeaf ppn perm a d) addr)) Φ := by
  iintro ⟨HmConf, HΦ⟩
  unfold PagingMode.translate_TLB_hit Functions.translate_TLB_hit
  reduce_closed_widths
  swp_run 20
  erw [tlb_get_pte_tlbEntryOf]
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
  erw [huse, m.tlb_get_ppn_tlbEntryOf, tlb_get_pbmt_kLeaf]
  swp_run 20
  iapply HΦ $$ HmConf

/-! ## Sv39 specializations -/

abbrev kptWalkOut := PagingMode.sv39.kptWalkOut
abbrev extract_vpnOf := PagingMode.sv39.extract_vpnOf
abbrev PTree.maps_walk_inj := PagingMode.sv39.maps_walk_inj
abbrev lookupRes := PagingMode.sv39.lookupRes
noncomputable abbrev pt_walk39 := PagingMode.sv39.pt_walk
abbrev pt_walk39_eq := PagingMode.sv39.pt_walk_eq
noncomputable abbrev add_to_TLB39 := PagingMode.sv39.add_to_TLB
abbrev add_to_TLB39_eq := PagingMode.sv39.add_to_TLB_eq
noncomputable abbrev translate_TLB_hit39 := PagingMode.sv39.translate_TLB_hit
abbrev translate_TLB_hit39_eq := PagingMode.sv39.translate_TLB_hit_eq
noncomputable abbrev translate_TLB_miss39 := PagingMode.sv39.translate_TLB_miss
abbrev translate_TLB_miss39_eq := PagingMode.sv39.translate_TLB_miss_eq
noncomputable abbrev translate39 := PagingMode.sv39.translate
abbrev swp_lookup_TLB_gen := PagingMode.sv39.swp_lookup_TLB_gen (GF := GF)
abbrev swp_lookup_TLB_kpt := PagingMode.sv39.swp_lookup_TLB_kpt (GF := GF)
abbrev swp_add_to_TLB_kpt := PagingMode.sv39.swp_add_to_TLB_kpt (GF := GF)
abbrev swp_translationMode_kpt := PagingMode.sv39.swp_translationMode_kpt (GF := GF)
abbrev swp_translate_TLB_cached := PagingMode.sv39.swp_translate_TLB_cached (GF := GF)

end MachCSL
