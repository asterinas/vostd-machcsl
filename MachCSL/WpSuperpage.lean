import MachCSL.Superpage
import MachCSL.WpPtWalkOwned

/-! Supervisor translation through owned mappings at any legal leaf level. -/

namespace MachCSL

variable [platform : Board] [TorRam]

open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode Std
open Sail
open LeanRV64D LeanRV64D.Functions

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- Validate a leaf above level zero. The entry retains the aligned PPN
and the result includes the skipped VPN indices. -/
theorem PagingMode.swp_pt_walk_super_own (m : PagingMode) [CurCtx]
    (cpu : CPU) (dq : DFrac) (c : MConf) (sie : Bool)
    (hok : SConfPhys (GF := GF) c sie) (lvl : Nat) (hl : lvl+1 ≤ m.rootLevel) (b0 : BitVec 44) (vpn : BitVec m.vpnBits)
    (acc : MemoryAccessType mem_payload) (hacc : kernelAccess acc) (mxr do_sum : Bool)
    (ppn : BitVec 44) (perm : KPerm) (a d : BitVec 1) (hperm : perm.allows acc = true) (u : Unit)
    (halign : pageAligned (lvl+1) ppn) (dq0 : DFrac) (h0 : pteAddrOk (pteAddr b0 (vpnIdx vpn (lvl+1))))
    (Φ : Result (PTW_Output m.width × Unit) (PTW_Error × Unit) → IProp GF) :
    confCells cpu dq Privilege.Supervisor c ∗ ctxTok cpu curCtx ∗
    bytesPointsTo (pteAddr b0 (vpnIdx vpn (lvl+1))) 8 dq0 (kLeaf ppn perm a d) ∗
    ▷ (confCells cpu dq Privilege.Supervisor c -∗ ctxTok cpu curCtx -∗
        bytesPointsTo (pteAddr b0 (vpnIdx vpn (lvl+1))) 8 dq0 (kLeaf ppn perm a d) -∗
        Φ (.Ok (m.pageOut (lvl+1) vpn ppn (kLeaf ppn perm a d) (pteAddr b0 (vpnIdx vpn (lvl+1))), u)))
    ⊢ swp cpu (m.pt_walk vpn acc Privilege.Supervisor mxr do_sum b0 (lvl+1) false u) Φ := by
  iintro ⟨HmConf, Htok, H0, HΦ⟩
  unfold PagingMode.pt_walk
  erw [Functions.pt_walk]
  have h4 : lvl+1 ≤ 4 := Nat.le_trans hl (by cases m <;> decide)
  have pos : (lvl + 1 >b 0) = true := by simp
  have ha (len : Nat) (h : len = 9 * (lvl+1)) :
      (BitVec.extractLsb' 0 len ppn != 0#len) = false := by
    subst len
    unfold pageAligned at halign
    simp [halign]
  have hp (off hi lo : Nat) (ho : off = 9 * (lvl+1))
      (hh : hi = 44 - 9 * (lvl+1)) (hlow : lo = 9 * (lvl+1)) :
      BitVec.setWidth 44 (BitVec.extractLsb' off hi ppn ++ BitVec.extractLsb' 0 lo vpn) =
        pagePpn (lvl+1) ppn vpn := by
    subst off hi lo
    rfl
  cases m
  all_goals
    simp only [PagingMode.width, Nat.reduceAdd]
    simp only [Functions.pagesize_bits, translate_PTE_addr]
    reduce_closed_widths
    swp_run 40
    reduce_closed_widths
    erw [wpWalkIndex vpn lvl _ (by simp only [Bool.false_and, Bool.false_eq_true, ite_false]; omega),
      pteAddr_add b0 (vpnIdx vpn (lvl+1))]
    iapply swp_bind
    iapply (swp_read_pte_ctx cpu dq c sie hok (pteAddr b0 (vpnIdx vpn (lvl+1))) h0.1 h0.2 dq0 (kLeaf ppn perm a d))
    iframe HmConf Htok H0
    inext
    iintro HmConf Htok H0
    have hnl : pte_is_non_leaf (Mk_PTE_Flags (BitVec.extractLsb' 0 8 (kLeaf ppn perm a d))) = false := by
      rw [flags_of_kLeaf']; exact nonLeaf_kLeaf perm a d
    have hG : _get_PTE_Flags_G (Mk_PTE_Flags (BitVec.extractLsb' 0 8 (kLeaf ppn perm a d))) = 0#1 := by
      rw [flags_of_kLeaf']; exact (kLeaf_flag_bits perm a d).2.2.1
    sail_norm
    try simp only [ext_of_kLeaf, ppn_of_kLeaf]
    swp_run 40
    try simp only [ext_of_kLeaf, ppn_of_kLeaf]
    swp_run 20
    iapply swp_bind
    iapply (swp_pte_is_invalid_kLeaf cpu dq c ppn perm a d)
    iframe HmConf
    iintro HmConf
    swp_run 40
    simp only [BitVec.setWidth_zero]
    erw [ha _ (by omega)]
    swp_run 20
    iapply swp_bind
    iapply (swp_check_PTE_permission_kLeaf cpu acc hacc mxr do_sum ppn perm a d hperm)
    conf_cases HmConf
    swp_run 40
    conf_intro HmConf
    have hb : page_based_mem_type_forwards (_get_PTE_Ext_PBMT 0#10) = pure .PBMT_PMA := rfl
    simp only [hb]
    by_cases h : (BitVec.extractLsb' 62 1 c.menvcfg == 0#1) = true
    all_goals
      simp only [h, ↓reduceIte]
      swp_run 10
      erw [hp _ _ _ (by omega) (by omega) (by omega)]
      unfold PagingMode.pageOut PagingMode.kptWalkOut
      iapply HΦ $$ HmConf Htok H0

/-- Only levels that the walk actually visits need addresses in RAM. -/
def OwnedPath.validTo {n : Nat} (p : OwnedPath) (vpn : BitVec n) (leaf lvl : Nat) : Prop :=
  ∀ i, leaf ≤ i → i ≤ lvl → pteAddrOk (p.addr vpn i)

/-- The pointer resources stop immediately above the leaf. -/
def OwnedPath.ptrsTo [CurCtx] {n : Nat} (p : OwnedPath) (vpn : BitVec n) (leaf : Nat) :
    Nat → IProp GF
  | 0 => iprop(emp)
  | i+1 => if leaf ≤ i then
      iprop(bytesPointsTo (p.addr vpn (i+1)) 8 (p.frac (i+1)) (ptrWithRSW (p.base i) (p.rsw (i+1))) ∗ p.ptrsTo vpn leaf i)
    else iprop(emp)

/-- Walk from any enclosing level, returning all pointer fractions and the leaf. -/
theorem PagingMode.swp_walk_page_own (m : PagingMode) [CurCtx]
    (cpu : CPU) (dq : DFrac) (c : MConf) (sie : Bool) (hok : SConfPhys (GF := GF) c sie)
    (p : OwnedPath) (vpn : BitVec m.vpnBits) (leaf lvl : Nat)
    (hleaf : leaf ≤ m.rootLevel) (hle : leaf ≤ lvl) (haddr : p.validTo vpn leaf lvl)
    (acc : MemoryAccessType mem_payload) (hacc : kernelAccess acc) (mxr do_sum : Bool)
    (ppn : BitVec 44) (perm : KPerm) (a d : BitVec 1) (hperm : perm.allows acc = true) (u : Unit)
    (halign : pageAligned leaf ppn) (dq0 : DFrac)
    (Φ : Result (PTW_Output m.width × Unit) (PTW_Error × Unit) → IProp GF) :
    confCells cpu dq Privilege.Supervisor c ∗ ctxTok cpu curCtx ∗ p.ptrsTo vpn leaf lvl ∗
    bytesPointsTo (p.addr vpn leaf) 8 dq0 (kLeaf ppn perm a d) ∗
    ▷ (confCells cpu dq Privilege.Supervisor c -∗ ctxTok cpu curCtx -∗ p.ptrsTo vpn leaf lvl -∗
        bytesPointsTo (p.addr vpn leaf) 8 dq0 (kLeaf ppn perm a d) -∗
        Φ (.Ok (m.pageOut leaf vpn ppn (kLeaf ppn perm a d) (p.addr vpn leaf), u)))
    ⊢ swp cpu (m.pt_walk vpn acc Privilege.Supervisor mxr do_sum (p.base lvl) lvl false u) Φ := by
  induction hle with
  | refl =>
    iintro ⟨Hc, Ht, Hp, Hl, HΦ⟩
    have ha := haddr leaf (by omega) (by omega)
    cases leaf with
    | zero =>
      iapply (m.swp_pt_walk_leaf_own cpu dq c sie hok (p.base 0) vpn acc hacc mxr do_sum ppn perm a d
        hperm u dq0 ha)
      iframe Hc Ht Hl
      inext
      iintro Hc Ht Hl
      simp only [PagingMode.pageOut, pagePpn_zero, PagingMode.kptWalkOut]
      iapply HΦ $$ Hc Ht Hp Hl
    | succ i =>
      iapply (m.swp_pt_walk_super_own cpu dq c sie hok i hleaf (p.base (i+1)) vpn acc hacc mxr do_sum
        ppn perm a d hperm u halign dq0 ha)
      iframe Hc Ht Hl
      inext
      iintro Hc Ht Hl
      iapply HΦ $$ Hc Ht Hp Hl
  | @step i hi ih =>
    have hi' : leaf ≤ i := hi
    simp only [OwnedPath.ptrsTo, ite_eq_left hi']
    iintro ⟨Hc, Ht, ⟨Hb, Hp⟩, Hl, HΦ⟩
    iapply (m.swp_pt_walk_ptr_own cpu dq c sie hok (p.base (i+1)) (p.base i) vpn i acc mxr do_sum u
      (p.frac (i+1)) (p.rsw (i+1)) (haddr _ (by omega) (by omega)))
    iframe Hc Ht Hb
    inext
    iintro Hc Ht Hb
    iapply (ih (fun j hj hj' => haddr j hj (by omega)))
    iframe Hc Ht Hp Hl
    inext
    iintro Hc Ht Hp Hl
    iapply HΦ $$ Hc Ht [Hb Hp] Hl
    iframe Hb Hp

/-- Cache the effective PPN using the leaf level supplied by the walk. -/
theorem PagingMode.swp_add_to_TLB_page (m : PagingMode) (cpu : CPU) (tlb : Tlb) (vpn : BitVec m.vpnBits) (ppn : BitVec 44)
    (level : Nat) (pte addr : BitVec 64) (Φ : Unit → IProp GF) :
    Register.tlb ↦ᵣ[cpu] tlb ∗
    ▷ (Register.tlb ↦ᵣ[cpu] (vectorUpdate tlb (tlbHash vpn) (some (pageEntry level vpn ppn pte addr))) -∗ Φ ())
    ⊢ swp cpu (m.add_to_TLB 0#16 vpn ppn pte (physaddr.Physaddr addr) level false) Φ := by
  iintro ⟨Htlb, HΦ⟩
  unfold PagingMode.add_to_TLB Functions.add_to_TLB
  rw [m.tlbHash_eq]
  cases m
  all_goals
    swp_run 40
    reduce_closed_widths
    simp only [BitVec.setWidth_eq, pageEntry, tlbEntryOf, PagingMode.vpnBits, PagingMode.width, Nat.reduceAdd, Nat.reduceSub]
    unfold tlb_add_callback
    iapply HΦ $$ Htlb

/-- On a usable hit the cached PTE supplies permissions and the current
VPN supplies the intra-page offset. -/
theorem PagingMode.swp_translate_TLB_page_cached (m : PagingMode) (cpu : CPU) (dq : DFrac) (c : MConf)
    (vpn fill : BitVec m.vpnBits) (level : Nat) (hl : level ≤ m.rootLevel)
    (acc : MemoryAccessType mem_payload) (hacc : kernelAccess acc)
    (mxr do_sum : Bool) (i : Nat) (addr : BitVec 64) (ppn : BitVec 44) (perm : KPerm)
    (a d : BitVec 1) (hperm : perm.allows acc = true)
    (huse : update_PTE_Bits (kLeaf ppn perm a d) acc .S_Stage = Pure.pure none) (u : Unit)
    (Φ : Result (BitVec 44 × page_based_mem_type × Unit) (PTW_Error × Unit) → IProp GF) :
    confCells cpu dq .Supervisor c ∗
    (confCells cpu dq .Supervisor c -∗ Φ (.Ok (pagePpn level ppn vpn, .PBMT_PMA, u)))
    ⊢ swp cpu (m.translate_TLB_hit 0#16 vpn acc .Supervisor mxr do_sum u i
        (pageEntry level fill (pagePpn level ppn fill) (kLeaf ppn perm a d) addr)) Φ := by
  iintro ⟨HmConf, HΦ⟩
  unfold PagingMode.translate_TLB_hit Functions.translate_TLB_hit
  reduce_closed_widths
  swp_run 20
  erw [tlb_get_pte_pageEntry]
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
  erw [huse, m.tlb_get_ppn_pageEntry level hl]
  swp_run 20
  unfold tlb_get_pbmt pageEntry tlbEntryOf
  iapply HΦ $$ HmConf

def pageTlbAfter {n : Nat} (leaf : Nat) (tlb tlb' : Tlb) (vpn : BitVec n) (ppn : BitVec 44) (perm : KPerm) (a d : BitVec 1)
    (addr : BitVec 64) : Prop :=
  tlb' = tlb ∨ tlb' = vectorUpdate tlb (tlbHash vpn) (some (pageEntry leaf vpn (pagePpn leaf ppn vpn) (kLeaf ppn perm a d) addr))

/-- A miss updates the single leaf, preserving its base PPN. The effective
PPN and the level go to Sail's TLB insertion. -/
theorem PagingMode.swp_page_miss_own (m : PagingMode) [CurCtx]
    (cpu : CPU) (dq : DFrac) (c : MConf) (sie : Bool)
    (hok : SConfPhys (GF := GF) c sie) (hadue : BitVec.extractLsb' 61 1 c.menvcfg = 1#1)
    (tlb : Tlb) (p : OwnedPath) (vpn : BitVec m.vpnBits) (leaf : Nat) (hl : leaf ≤ m.rootLevel)
    (haddr : p.validTo vpn leaf m.rootLevel)
    (acc : MemoryAccessType mem_payload) (hacc : kernelAccess acc) (mxr do_sum : Bool)
    (ppn : BitVec 44) (perm : KPerm) (a d : BitVec 1) (hperm : perm.allows acc = true)
    (halign : pageAligned leaf ppn) (u : Unit)
    (Φ : Result (BitVec 44 × page_based_mem_type × Unit) (PTW_Error × Unit) → IProp GF) :
    confCells cpu dq Privilege.Supervisor c ∗ ctxTok cpu curCtx ∗ p.ptrsTo vpn leaf m.rootLevel ∗
    bytesPointsTo (p.addr vpn leaf) 8 (DFrac.own 1) (kLeaf ppn perm a d) ∗
    Register.tlb ↦ᵣ[cpu] tlb ∗
    (confCells cpu dq Privilege.Supervisor c -∗ ctxTok cpu curCtx -∗ p.ptrsTo vpn leaf m.rootLevel -∗
        ∀ (a' d' : BitVec 1), bytesPointsTo (p.addr vpn leaf) 8 (DFrac.own 1) (kLeaf ppn perm a' d') -∗
        ∀ (tlb' : Tlb), Register.tlb ↦ᵣ[cpu] tlb' -∗
        ⌜pageTlbAfter leaf tlb tlb' vpn ppn perm a' d' (p.addr vpn leaf)⌝ -∗
        Φ (.Ok (pagePpn leaf ppn vpn, page_based_mem_type.PBMT_PMA, u)))
    ⊢ swp cpu (m.translate_TLB_miss 0#16 (p.base m.rootLevel) vpn acc Privilege.Supervisor mxr do_sum u) Φ := by
  have walkEq := m.pt_walk_eq
  have rootEq := m.get_root_level_eq
  have addEq := m.add_to_TLB_eq
  have hwalk := m.swp_walk_page_own cpu dq c sie hok p vpn leaf m.rootLevel hl hl haddr acc hacc mxr do_sum
    ppn perm a d hperm u halign (DFrac.own 1)
  have hadd := m.swp_add_to_TLB_page (GF := GF) cpu tlb vpn (pagePpn leaf ppn vpn) leaf
  cases m
  all_goals
    simp only [PagingMode.width, PagingMode.vpnBits, Nat.reduceAdd, Nat.reduceSub] at walkEq rootEq addEq hwalk
    iintro ⟨HmConf, Htok, Hp, H0, Htlb, HΦ⟩
    unfold PagingMode.translate_TLB_miss Functions.translate_TLB_miss
    simp only [PagingMode.width, Nat.reduceAdd]
    reduce_closed_widths
    swp_run 20
    erw [walkEq, rootEq]
    iapply swp_bind
    iapply hwalk
    iframe HmConf Htok Hp H0
    inext
    iintro HmConf Htok Hp H0
    unfold PagingMode.pageOut PagingMode.kptWalkOut
    swp_run 20
    iapply swp_bind
    iapply (swp_update_and_write_pte_own cpu dq c sie hok hadue acc hacc _ (haddr leaf (by omega) hl) ppn perm a d u)
    iframe HmConf Htok H0
    iintro HmConf Htok %pte %a' %d' %hp H0
    rcases hp with ⟨rfl, rfl, rfl⟩ | rfl
    all_goals
      swp_run 20
      erw [addEq]
      iapply swp_bind
      iapply (hadd (kLeaf ppn perm a' d') _)
      iframe Htlb
      inext
      iintro Htlb
      swp_run 20
      iapply HΦ $$ HmConf Htok Hp %a' %d' H0 %_ Htlb
      ipureintro; exact Or.inr rfl

/-- A matching tag may have been inserted by another VPN in the same page. -/
def pageTlbOk {n : Nat} (leaf : Nat) (tlb : Tlb) (vpn : BitVec n) (ppn : BitVec 44)
    (perm : KPerm) (addr : BitVec 64) : Prop :=
  ∀ ent, tlb[tlbHash vpn]'(tlbHash_lt vpn) = some ent →
    match_TLB_Entry ent 0#16 0#14 (BitVec.signExtend 47 vpn) .S_Stage = true →
    ∃ fill : BitVec n, ∃ ac dc : BitVec 1,
      ent = pageEntry leaf fill (pagePpn leaf ppn fill) (kLeaf ppn perm ac dc) addr

/-- Reuse the translation premise for another access through this leaf.
The next VPN can have a different TLB index, or the same one. -/
theorem pageTlbOk.after {n leaf : Nat} {tlb tlb' : Tlb} {vpn other : BitVec n}
    {ppn : BitVec 44} {perm : KPerm} {a d : BitVec 1} {addr : BitVec 64}
    (hok : pageTlbOk leaf tlb other ppn perm addr)
    (h : pageTlbAfter leaf tlb tlb' vpn ppn perm a d addr) :
    pageTlbOk leaf tlb' other ppn perm addr := by
  rcases h with rfl | rfl
  · exact hok
  intro ent hget hmatch
  rw [vectorUpdate, Vector.getElem_set! (tlbHash_lt other)] at hget
  split at hget
  · exact ⟨vpn, a, d, (Option.some.inj hget).symm⟩
  · exact hok ent hget hmatch

/-- The TLB hit and the walk share the same owned path. A hit requiring
an A/D update is re-walked, with full write permission on the leaf only. -/
theorem PagingMode.swp_translateAddr_page_own (m : PagingMode) [CurCtx]
    (cpu : CPU) (dq : DFrac) (c : MConf) (sie : Bool) (p : OwnedPath)
    (hok : m.SConfKpt (GF := GF) c (p.base m.rootLevel) sie) (tlb : Tlb) (va : BitVec 64)
    (hcanon : m.canonical va)
    (acc : MemoryAccessType mem_payload) (hacc : kernelAccess acc)
    (ppn : BitVec 44) (perm : KPerm) (a d : BitVec 1) (hperm : perm.allows acc = true)
    (leaf : Nat) (hl : leaf ≤ m.rootLevel) (halign : pageAligned leaf ppn)
    (haddr : p.validTo (m.vpnOf va) leaf m.rootLevel)
    (htlb : pageTlbOk leaf tlb (m.vpnOf va) ppn perm (p.addr (m.vpnOf va) leaf))
    (Φ : Result (physaddr × page_based_mem_type × Unit) (ExceptionContext × Unit) → IProp GF) :
    confCells cpu dq Privilege.Supervisor c ∗ ctxTok cpu curCtx ∗ p.ptrsTo (m.vpnOf va) leaf m.rootLevel ∗
    bytesPointsTo (p.addr (m.vpnOf va) leaf) 8 (DFrac.own 1) (kLeaf ppn perm a d) ∗
    Register.tlb ↦ᵣ[cpu] tlb ∗
    (confCells cpu dq Privilege.Supervisor c -∗ ctxTok cpu curCtx -∗ p.ptrsTo (m.vpnOf va) leaf m.rootLevel -∗
        ∀ (a' d' : BitVec 1),
        bytesPointsTo (p.addr (m.vpnOf va) leaf) 8 (DFrac.own 1) (kLeaf ppn perm a' d') -∗
        ∀ (tlb' : Tlb), Register.tlb ↦ᵣ[cpu] tlb' -∗
        ⌜pageTlbAfter leaf tlb tlb' (m.vpnOf va) ppn perm a' d' (p.addr (m.vpnOf va) leaf)⌝ -∗
        Φ (.Ok (physaddr.Physaddr (BitVec.setWidth 64 (pagePpn leaf ppn (m.vpnOf va) ++ BitVec.extractLsb' 0 12 va)),
          page_based_mem_type.PBMT_PMA, ())))
    ⊢ swp cpu (translateAddr (virtaddr.Virtaddr va) acc .Supervisor) Φ := by
  let R : IProp GF := iprop% ctxTok cpu curCtx ∗ p.ptrsTo (m.vpnOf va) leaf m.rootLevel ∗
    bytesPointsTo (p.addr (m.vpnOf va) leaf) 8 (DFrac.own 1) (kLeaf ppn perm a d)
  let Q : IProp GF := iprop% ctxTok cpu curCtx ∗ p.ptrsTo (m.vpnOf va) leaf m.rootLevel ∗
    ∃ a' d' tlb', bytesPointsTo (p.addr (m.vpnOf va) leaf) 8 (DFrac.own 1) (kLeaf ppn perm a' d') ∗
      Register.tlb ↦ᵣ[cpu] tlb' ∗ ⌜pageTlbAfter leaf tlb tlb' (m.vpnOf va) ppn perm a' d' (p.addr (m.vpnOf va) leaf)⌝
  refine Entails.trans ?_ (m.swp_translateAddr_via cpu dq c sie (p.base m.rootLevel) hok tlb va hcanon acc
    hacc (pagePpn leaf ppn (m.vpnOf va)) R Q ?_ ?_ Φ)
  · unfold R Q
    iintro ⟨Hc, Ht, Hp, H0, Htlb, HΦ⟩
    iframe Hc Ht Hp H0 Htlb
    iintro Hc ⟨Ht, Hp, %a', %d', %tlb', H0, Htlb, %htlb'⟩
    iapply HΦ $$ Hc Ht Hp %a' %d' H0 %tlb' Htlb %htlb'
  · intro mxr do_sum i ent hhit huse Ψ
    obtain ⟨hi, hget, hm⟩ := hhit
    obtain ⟨fill, ac, dc, hent⟩ := htlb ent hget hm
    rw [hent, tlb_get_pte_pageEntry] at huse
    unfold R Q
    iintro ⟨Hc, Htlb, ⟨Ht, Hp, H0⟩, HΨ⟩
    subst ent
    iapply (m.swp_translate_TLB_page_cached cpu dq c (m.vpnOf va) fill leaf hl acc hacc
      mxr do_sum i _ ppn perm ac dc hperm huse ())
    iframe Hc
    iintro Hc
    iapply HΨ $$ Hc [Ht Hp H0 Htlb]
    iframe Ht Hp
    iexists a, d, tlb
    iframe H0 Htlb
    ipureintro
    exact Or.inl rfl
  · intro mxr do_sum Ψ
    unfold R Q
    iintro ⟨Hc, Htlb, ⟨Ht, Hp, H0⟩, HΨ⟩
    iapply (m.swp_page_miss_own cpu dq c sie hok.1 hok.2.2.2.2 tlb p (m.vpnOf va) leaf hl haddr acc
      hacc mxr do_sum ppn perm a d hperm halign ())
    iframe Hc Ht Hp H0 Htlb
    iintro Hc Ht Hp %a' %d' H0 %tlb' Htlb %htlb'
    iapply HΨ $$ Hc [Ht Hp H0 Htlb]
    iframe Ht Hp
    iexists a', d', tlb'
    iframe H0 Htlb
    ipureintro; exact htlb'

end MachCSL
