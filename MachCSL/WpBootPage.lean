import MachCSL.WpSuperpage

/-! OSTD bootstrap translation. A leaf with exactly V/R/W/X/A/D set is
supervisor-only, non-global and uses the default physical memory type.
Hardware never needs to change its A/D bits, so even the leaf can be
owned fractionally. No RWX constructor is added to the kernel's KPerm. -/

namespace MachCSL

variable [platform : Board] [TorRam]

open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode Std
open Sail LeanRV64D LeanRV64D.Functions

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def bootLeaf (ppn : BitVec 44) : BitVec 64 := mkPte ppn 0xcf#8

theorem bootLeaf_flags (ppn : BitVec 44) :
    BitVec.extractLsb' 0 8 (bootLeaf ppn) = 0xcf#8 := flags_of_mkPte _ _

theorem bootLeaf_ext (ppn : BitVec 44) : ext_bits_of_PTE (bootLeaf ppn) = 0#10 :=
  ext_of_mkPte _ _

theorem bootLeaf_ppn (ppn : BitVec 44) : PPN_of_PTE (bootLeaf ppn) = ppn :=
  ppn_of_mkPte _ _

theorem bootLeaf_no_update (ppn : BitVec 44) (acc : MemoryAccessType mem_payload)
    (hacc : kernelAccess acc) :
    update_PTE_Bits (bootLeaf ppn) acc .S_Stage = pure none := by
  rcases hacc with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [update_PTE_Bits, bootLeaf, flags_of_mkPte] <;> rfl

private theorem swp_boot_valid (cpu : CPU) (dq : DFrac) (c : MConf)
    (ppn : BitVec 44) (Φ : Bool → IProp GF) :
    confCells cpu dq Privilege.Supervisor c ∗ (confCells cpu dq Privilege.Supervisor c -∗ Φ false)
    ⊢ swp cpu (pte_is_invalid (Mk_PTE_Flags (BitVec.extractLsb' 0 8 (bootLeaf ppn)))
        0#10 .S_Stage) Φ := by
  iintro ⟨HmConf, HΦ⟩
  conf_cases HmConf
  rw [bootLeaf_flags]
  unfold pte_is_invalid
  swp_run 60
  conf_intro HmConf
  iapply HΦ $$ HmConf

private theorem swp_boot_permission (cpu : CPU) (acc : MemoryAccessType mem_payload)
    (hacc : kernelAccess acc) (mxr do_sum : Bool) (ppn : BitVec 44)
    (e : BitVec 10) (u : Unit) (Φ : PTE_Check → IProp GF) :
    Φ (PTE_Check.PTE_Check_Success ()) ⊢
      swp cpu (check_PTE_permission acc Privilege.Supervisor .S_Stage mxr do_sum
        (Mk_PTE_Flags (BitVec.extractLsb' 0 8 (bootLeaf ppn))) e u) Φ := by
  iintro HΦ
  rw [bootLeaf_flags]
  unfold check_PTE_permission
  rcases hacc with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    swp_run 80
    iexact HΦ

/-- Stop at the actual leaf level and retain its original word and address. -/
theorem PagingMode.swp_pt_walk_boot_leaf (m : PagingMode) [CurCtx]
    (cpu : CPU) (dq : DFrac) (c : MConf) (sie : Bool)
    (hok : SConfPhys (GF := GF) c sie) (lvl : Nat) (hl : lvl ≤ m.rootLevel) (b0 : BitVec 44) (vpn : BitVec m.vpnBits)
    (acc : MemoryAccessType mem_payload) (hacc : kernelAccess acc) (mxr do_sum : Bool)
    (ppn : BitVec 44) (u : Unit)
    (halign : pageAligned lvl ppn) (dq0 : DFrac) (h0 : pteAddrOk (pteAddr b0 (vpnIdx vpn lvl)))
    (Φ : Result (PTW_Output m.width × Unit) (PTW_Error × Unit) → IProp GF) :
    confCells cpu dq Privilege.Supervisor c ∗ ctxTok cpu curCtx ∗
    bytesPointsTo (pteAddr b0 (vpnIdx vpn lvl)) 8 dq0 (bootLeaf ppn) ∗
    ▷ (confCells cpu dq Privilege.Supervisor c -∗ ctxTok cpu curCtx -∗
        bytesPointsTo (pteAddr b0 (vpnIdx vpn lvl)) 8 dq0 (bootLeaf ppn) -∗
        Φ (.Ok (m.pageOut lvl vpn ppn (bootLeaf ppn) (pteAddr b0 (vpnIdx vpn lvl)), u)))
    ⊢ swp cpu (m.pt_walk vpn acc Privilege.Supervisor mxr do_sum b0 lvl false u) Φ := by
  iintro ⟨HmConf, Htok, H0, HΦ⟩
  unfold PagingMode.pt_walk
  erw [Functions.pt_walk]
  have h4 : lvl ≤ 4 := Nat.le_trans hl (by cases m <;> decide)
  have pos (n : Nat) : (n + 1 >b 0) = true := by simp
  have ha (len : Nat) (h : len = 9 * lvl) :
      (BitVec.extractLsb' 0 len ppn != 0#len) = false := by
    subst len
    unfold pageAligned at halign
    simp [halign]
  have hp (off hi lo : Nat) (ho : off = 9 * lvl)
      (hh : hi = 44 - 9 * lvl) (hlow : lo = 9 * lvl) :
      BitVec.setWidth 44 (BitVec.extractLsb' off hi ppn ++ BitVec.extractLsb' 0 lo vpn) =
        pagePpn lvl ppn vpn := by
    subst off hi lo
    rfl
  cases m <;> cases lvl
  all_goals
    simp only [PagingMode.width, Nat.reduceAdd]
    simp only [Functions.pagesize_bits, translate_PTE_addr]
    reduce_closed_widths
    swp_run 40
    reduce_closed_widths
    first
    | erw [pteAddr_add b0 (vpnIdx vpn 0)]
    | erw [wpWalkIndex vpn _ _ (by simp only [Bool.false_and, Bool.false_eq_true, ite_false]; omega),
        pteAddr_add b0 (vpnIdx vpn _)]
    iapply swp_bind
    iapply (swp_read_pte_ctx cpu dq c sie hok _ h0.1 h0.2 dq0 (bootLeaf ppn))
    iframe HmConf Htok H0
    inext
    iintro HmConf Htok H0
    have hnl : pte_is_non_leaf (Mk_PTE_Flags (BitVec.extractLsb' 0 8 (bootLeaf ppn))) = false := by
      rw [bootLeaf_flags]; decide
    have hG : _get_PTE_Flags_G (Mk_PTE_Flags (BitVec.extractLsb' 0 8 (bootLeaf ppn))) = 0#1 := by
      rw [bootLeaf_flags]; decide
    sail_norm
    try simp only [bootLeaf_ext, bootLeaf_ppn]
    swp_run 40
    try simp only [bootLeaf_ext, bootLeaf_ppn]
    swp_run 20
    iapply swp_bind
    iapply (swp_boot_valid cpu dq c ppn)
    iframe HmConf
    iintro HmConf
    swp_run 40
    try
      simp only [BitVec.setWidth_zero]
      erw [ha _ (by omega)]
      swp_run 20
    iapply swp_bind
    iapply (swp_boot_permission cpu acc hacc mxr do_sum ppn)
    conf_cases HmConf
    try simp only [pos, ↓reduceIte]
    swp_run 40
    conf_intro HmConf
    have hb : page_based_mem_type_forwards (_get_PTE_Ext_PBMT 0#10) = pure .PBMT_PMA := rfl
    have hz : BitVec.setWidth 44 (BitVec.setWidth 45 ppn) = ppn := by
      rw [BitVec.setWidth_setWidth_of_le ppn (by decide), BitVec.setWidth_eq]
    simp only [hb]
    try simp only [hz]
    by_cases h : (BitVec.extractLsb' 62 1 c.menvcfg == 0#1) = true
    all_goals
      simp only [h, ↓reduceIte]
      swp_run 10
      try erw [hp _ _ _ (by omega) (by omega) (by omega)]
      unfold PagingMode.pageOut PagingMode.kptWalkOut
      try simp only [pagePpn_zero]
      iapply HΦ $$ HmConf Htok H0

/-- Walk from any enclosing level, returning all pointer fractions and the leaf. -/
theorem PagingMode.swp_walk_boot (m : PagingMode) [CurCtx]
    (cpu : CPU) (dq : DFrac) (c : MConf) (sie : Bool) (hok : SConfPhys (GF := GF) c sie)
    (p : OwnedPath) (vpn : BitVec m.vpnBits) (leaf lvl : Nat)
    (hleaf : leaf ≤ m.rootLevel) (hle : leaf ≤ lvl) (haddr : p.validTo vpn leaf lvl)
    (acc : MemoryAccessType mem_payload) (hacc : kernelAccess acc) (mxr do_sum : Bool)
    (ppn : BitVec 44) (u : Unit)
    (halign : pageAligned leaf ppn) (dq0 : DFrac)
    (Φ : Result (PTW_Output m.width × Unit) (PTW_Error × Unit) → IProp GF) :
    confCells cpu dq Privilege.Supervisor c ∗ ctxTok cpu curCtx ∗ p.ptrsTo vpn leaf lvl ∗
    bytesPointsTo (p.addr vpn leaf) 8 dq0 (bootLeaf ppn) ∗
    ▷ (confCells cpu dq Privilege.Supervisor c -∗ ctxTok cpu curCtx -∗ p.ptrsTo vpn leaf lvl -∗
        bytesPointsTo (p.addr vpn leaf) 8 dq0 (bootLeaf ppn) -∗
        Φ (.Ok (m.pageOut leaf vpn ppn (bootLeaf ppn) (p.addr vpn leaf), u)))
    ⊢ swp cpu (m.pt_walk vpn acc Privilege.Supervisor mxr do_sum (p.base lvl) lvl false u) Φ := by
  induction hle with
  | refl =>
    iintro ⟨Hc, Ht, Hp, Hl, HΦ⟩
    have ha := haddr leaf (by omega) (by omega)
    iapply (m.swp_pt_walk_boot_leaf cpu dq c sie hok leaf hleaf (p.base leaf) vpn acc hacc mxr do_sum
      ppn u halign dq0 ha)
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

/-- On a usable hit the cached PTE supplies permissions and the current
VPN supplies the intra-page offset. -/
theorem PagingMode.swp_translate_TLB_boot_cached (m : PagingMode) (cpu : CPU) (dq : DFrac) (c : MConf)
    (vpn fill : BitVec m.vpnBits) (level : Nat) (hl : level ≤ m.rootLevel)
    (acc : MemoryAccessType mem_payload) (hacc : kernelAccess acc)
    (mxr do_sum : Bool) (i : Nat) (addr : BitVec 64) (ppn : BitVec 44) (u : Unit)
    (Φ : Result (BitVec 44 × page_based_mem_type × Unit) (PTW_Error × Unit) → IProp GF) :
    confCells cpu dq .Supervisor c ∗
    (confCells cpu dq .Supervisor c -∗ Φ (.Ok (pagePpn level ppn vpn, .PBMT_PMA, u)))
    ⊢ swp cpu (m.translate_TLB_hit 0#16 vpn acc .Supervisor mxr do_sum u i
        (pageEntry level fill (pagePpn level ppn fill) (bootLeaf ppn) addr)) Φ := by
  iintro ⟨HmConf, HΦ⟩
  unfold PagingMode.translate_TLB_hit Functions.translate_TLB_hit
  reduce_closed_widths
  swp_run 20
  erw [tlb_get_pte_pageEntry]
  simp only [bootLeaf_ext]
  iapply swp_bind
  iapply (swp_boot_valid cpu dq c ppn)
  iframe HmConf
  iintro HmConf
  swp_run 20
  iapply swp_bind
  iapply (swp_boot_permission cpu acc hacc mxr do_sum ppn)
  swp_run 20
  unfold update_and_write_pte
  erw [bootLeaf_no_update ppn acc hacc, m.tlb_get_ppn_pageEntry level hl]
  swp_run 20
  unfold tlb_get_pbmt pageEntry tlbEntryOf
  iapply HΦ $$ HmConf

/-- A hit in the selected slot must refer to this bootstrap leaf.
Any other slot and a miss are unconstrained. -/
def bootTlbOk {n : Nat} (leaf : Nat) (tlb : Tlb) (vpn : BitVec n) (ppn : BitVec 44)
    (addr : BitVec 64) : Prop :=
  ∀ ent, tlb[tlbHash vpn]'(tlbHash_lt vpn) = some ent →
    match_TLB_Entry ent 0#16 0#14 (BitVec.signExtend 47 vpn) .S_Stage = true →
    ∃ fill : BitVec n, ent = pageEntry leaf fill (pagePpn leaf ppn fill) (bootLeaf ppn) addr

/-- Two VPNs share every PTE from the root down to the given leaf. -/
def sameLeafIndices {n : Nat} (leaf root : Nat) (vpn other : BitVec n) : Prop :=
  ∀ i, leaf ≤ i → i ≤ root → vpnIdx vpn i = vpnIdx other i

/-- Every matching slot for the entire mapping agrees with this leaf.
Unrelated entries, e.g. a surviving identity translation, are allowed. -/
def bootRangeOk {n : Nat} (leaf root : Nat) (tlb : Tlb) (vpn : BitVec n)
    (ppn : BitVec 44) (addr : BitVec 64) : Prop :=
  ∀ other, sameLeafIndices leaf root vpn other → bootTlbOk leaf tlb other ppn addr

theorem bootRangeOk.fill {n leaf root : Nat} {tlb : Tlb} {vpn : BitVec n}
    {ppn : BitVec 44} {addr : BitVec 64} (hok : bootRangeOk leaf root tlb vpn ppn addr) :
    bootRangeOk leaf root (vectorUpdate tlb (tlbHash vpn)
      (some (pageEntry leaf vpn (pagePpn leaf ppn vpn) (bootLeaf ppn) addr))) vpn ppn addr := by
  intro other hidx ent hget hmatch
  rw [vectorUpdate, Vector.getElem_set! (tlbHash_lt other)] at hget
  split at hget
  · exact ⟨vpn, (Option.some.inj hget).symm⟩
  · exact hok other hidx ent hget hmatch

theorem OwnedPath.ptrsTo_eq_of_indices [CurCtx] {n leaf root : Nat} (p : OwnedPath)
    {vpn other : BitVec n} (h : sameLeafIndices leaf root vpn other) :
    p.ptrsTo (GF := GF) vpn leaf root = p.ptrsTo other leaf root := by
  induction root with
  | zero => rfl
  | succ i ih =>
    simp only [ptrsTo]
    by_cases hi : leaf ≤ i
    · have ha : p.addr vpn (i+1) = p.addr other (i+1) := by
        rw [addr, addr, h _ (by omega) (by omega)]
      rw [ite_eq_left hi, ite_eq_left hi, ha, ih (fun j hj hj' => h j hj (by omega))]
    · rw [ite_eq_right hi, ite_eq_right hi]

/-- Ownership of just the entries read by this translation. -/
def OwnedPath.bootWords [CurCtx] {n : Nat} (p : OwnedPath) (cpu : CPU) (vpn : BitVec n)
    (leaf root : Nat) (ppn : BitVec 44) : IProp GF := iprop%
  ctxTok cpu curCtx ∗ p.ptrsTo vpn leaf root ∗
  bytesPointsTo (p.addr vpn leaf) 8 (p.frac leaf) (bootLeaf ppn)

/-- Reusable translation resource for every subpage of one bootstrap leaf. -/
def PagingMode.bootPage (m : PagingMode) [CurCtx] (cpu : CPU) (p : OwnedPath)
    (vpn : BitVec m.vpnBits) (leaf : Nat) (ppn : BitVec 44) : IProp GF := iprop%
  p.bootWords cpu vpn leaf m.rootLevel ppn ∗
  ∃ tlb : Tlb, Register.tlb ↦ᵣ[cpu] tlb ∗ ⌜bootRangeOk leaf m.rootLevel tlb vpn ppn (p.addr vpn leaf)⌝

/-- Change the VPN used to present the resource without touching the
TLB. The new access may use another slot, or a masked hit in the same slot. -/
theorem PagingMode.bootPage_eq (m : PagingMode) [CurCtx] (cpu : CPU) (p : OwnedPath)
    {vpn other : BitVec m.vpnBits} {leaf : Nat} (ppn : BitVec 44) (hl : leaf ≤ m.rootLevel)
    (h : sameLeafIndices leaf m.rootLevel vpn other) :
    m.bootPage (GF := GF) cpu p vpn leaf ppn = m.bootPage cpu p other leaf ppn := by
  have ha : p.addr vpn leaf = p.addr other leaf := by rw [OwnedPath.addr, OwnedPath.addr, h _ (Nat.le_refl _) hl]
  have he : ∀ u, sameLeafIndices leaf m.rootLevel vpn u = sameLeafIndices leaf m.rootLevel other u := by
    intro u
    exact propext ⟨fun hv i hi hj => (h i hi hj).symm.trans (hv i hi hj),
      fun hu i hi hj => (h i hi hj).trans (hu i hi hj)⟩
  unfold bootPage OwnedPath.bootWords bootRangeOk
  simp only [ha, he, p.ptrsTo_eq_of_indices h]

/-- A client may need a stronger TLB invariant across a sequence of
translations, for example to track all surviving entries across a fence. -/
def PagingMode.bootPageWith (m : PagingMode) [CurCtx] (cpu : CPU) (p : OwnedPath)
    (vpn : BitVec m.vpnBits) (leaf : Nat) (ppn : BitVec 44) (Q : Tlb → Prop) : IProp GF := iprop%
  p.bootWords cpu vpn leaf m.rootLevel ppn ∗
  ∃ tlb : Tlb, Register.tlb ↦ᵣ[cpu] tlb ∗ ⌜Q tlb⌝

/-- A miss fills the TLB from the walk. Because A and D were set,
no conditional store, retry or loss of ownership is possible. -/
theorem PagingMode.swp_boot_miss (m : PagingMode) [CurCtx]
    (cpu : CPU) (dq : DFrac) (c : MConf) (sie : Bool) (hok : SConfPhys (GF := GF) c sie)
    (tlb : Tlb) (p : OwnedPath) (vpn : BitVec m.vpnBits) (leaf : Nat) (hl : leaf ≤ m.rootLevel)
    (haddr : p.validTo vpn leaf m.rootLevel)
    (acc : MemoryAccessType mem_payload) (hacc : kernelAccess acc) (mxr do_sum : Bool)
    (ppn : BitVec 44) (halign : pageAligned leaf ppn)
    (Q : Tlb → Prop)
    (hfill : Q (vectorUpdate tlb (tlbHash vpn)
      (some (pageEntry leaf vpn (pagePpn leaf ppn vpn) (bootLeaf ppn) (p.addr vpn leaf)))))
    (Φ : Result (BitVec 44 × page_based_mem_type × Unit) (PTW_Error × Unit) → IProp GF) :
    confCells cpu dq .Supervisor c ∗ Register.tlb ↦ᵣ[cpu] tlb ∗
    p.bootWords cpu vpn leaf m.rootLevel ppn ∗
    (confCells cpu dq .Supervisor c -∗ m.bootPageWith cpu p vpn leaf ppn Q -∗
      Φ (.Ok (pagePpn leaf ppn vpn, .PBMT_PMA, ())))
    ⊢ swp cpu (m.translate_TLB_miss 0#16 (p.base m.rootLevel) vpn acc .Supervisor mxr do_sum ()) Φ := by
  have walkEq := m.pt_walk_eq
  have rootEq := m.get_root_level_eq
  have addEq := m.add_to_TLB_eq
  have hwalk := m.swp_walk_boot cpu dq c sie hok p vpn leaf m.rootLevel hl hl haddr acc hacc
    mxr do_sum ppn () halign (p.frac leaf)
  have hadd := m.swp_add_to_TLB_page (GF := GF) cpu tlb vpn (pagePpn leaf ppn vpn) leaf
  cases m
  all_goals
    simp only [PagingMode.width, PagingMode.vpnBits, Nat.reduceAdd, Nat.reduceSub] at walkEq rootEq addEq hwalk
    unfold OwnedPath.bootWords
    iintro ⟨HmConf, Htlb, ⟨Htok, Hp, H0⟩, HΦ⟩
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
    unfold update_and_write_pte
    erw [bootLeaf_no_update ppn acc hacc]
    swp_run 20
    erw [addEq]
    iapply swp_bind
    iapply (hadd (bootLeaf ppn) _)
    iframe Htlb
    inext
    iintro Htlb
    swp_run 20
    iapply HΦ $$ HmConf [Htok Hp H0 Htlb]
    unfold PagingMode.bootPageWith OwnedPath.bootWords
    iframe Htok Hp H0
    iexists _
    iframe Htlb
    ipureintro
    exact hfill

/-- Preserve any TLB property that justifies hits and is closed under
inserting this translation. -/
theorem PagingMode.swp_translateAddr_boot_with (m : PagingMode) [CurCtx]
    (cpu : CPU) (dq : DFrac) (c : MConf) (sie : Bool) (p : OwnedPath)
    (hok : m.SConfKpt (GF := GF) c (p.base m.rootLevel) sie)
    (va : BitVec 64) (hcanon : m.canonical va)
    (acc : MemoryAccessType mem_payload) (hacc : kernelAccess acc)
    (ppn : BitVec 44) (leaf : Nat) (hl : leaf ≤ m.rootLevel) (halign : pageAligned leaf ppn)
    (haddr : p.validTo (m.vpnOf va) leaf m.rootLevel)
    (Q : Tlb → Prop)
    (hgood : ∀ tlb, Q tlb → bootTlbOk leaf tlb (m.vpnOf va) ppn (p.addr (m.vpnOf va) leaf))
    (hfill : ∀ tlb, Q tlb → Q (vectorUpdate tlb (tlbHash (m.vpnOf va))
      (some (pageEntry leaf (m.vpnOf va) (pagePpn leaf ppn (m.vpnOf va)) (bootLeaf ppn)
        (p.addr (m.vpnOf va) leaf)))))
    (Φ : Result (physaddr × page_based_mem_type × Unit) (ExceptionContext × Unit) → IProp GF) :
    confCells cpu dq .Supervisor c ∗ m.bootPageWith cpu p (m.vpnOf va) leaf ppn Q ∗
    (confCells cpu dq .Supervisor c -∗ m.bootPageWith cpu p (m.vpnOf va) leaf ppn Q -∗
      Φ (.Ok (physaddr.Physaddr (BitVec.setWidth 64
        (pagePpn leaf ppn (m.vpnOf va) ++ BitVec.extractLsb' 0 12 va)), .PBMT_PMA, ())))
    ⊢ swp cpu (translateAddr (virtaddr.Virtaddr va) acc .Supervisor) Φ := by
  unfold PagingMode.bootPageWith
  iintro ⟨Hc, Hpage, HΦ⟩
  icases Hpage with ⟨Hwords, %tlb, Htlb, %htlb⟩
  have hh : ∀ (mxr do_sum : Bool) (i : Nat) (ent : TLB_Entry), lookupHit tlb (m.vpnOf va) (some (i, ent)) →
      update_PTE_Bits (tlb_get_pte 8 ent) acc .S_Stage = pure none →
      ∀ Ψ : Result (BitVec 44 × page_based_mem_type × Unit) (PTW_Error × Unit) → IProp GF,
      confCells cpu dq .Supervisor c ∗ Register.tlb ↦ᵣ[cpu] tlb ∗
      p.bootWords cpu (m.vpnOf va) leaf m.rootLevel ppn ∗
      (confCells cpu dq .Supervisor c -∗ m.bootPageWith cpu p (m.vpnOf va) leaf ppn Q -∗
        Ψ (.Ok (pagePpn leaf ppn (m.vpnOf va), .PBMT_PMA, ())))
      ⊢ swp cpu (m.translate_TLB_hit 0#16 (m.vpnOf va) acc .Supervisor mxr do_sum () i ent) Ψ := by
    intro mxr do_sum i ent hhit _ Ψ
    obtain ⟨_, hget, hm⟩ := hhit
    obtain ⟨fill, rfl⟩ := hgood tlb htlb ent hget hm
    iintro ⟨Hc, Htlb, Hwords, HΨ⟩
    iapply (m.swp_translate_TLB_boot_cached cpu dq c (m.vpnOf va) fill leaf hl acc hacc
      mxr do_sum i _ ppn ())
    iframe Hc
    iintro Hc
    iapply HΨ $$ Hc [Hwords Htlb]
    unfold PagingMode.bootPageWith
    iframe Hwords
    iexists tlb
    iframe Htlb
    ipureintro
    exact htlb
  iapply (m.swp_translateAddr_via cpu dq c sie (p.base m.rootLevel) hok tlb va hcanon acc hacc
    (pagePpn leaf ppn (m.vpnOf va)) (p.bootWords cpu (m.vpnOf va) leaf m.rootLevel ppn)
    (m.bootPageWith cpu p (m.vpnOf va) leaf ppn Q) hh
    (fun mxr do_sum => m.swp_boot_miss cpu dq c sie hok.1 tlb p (m.vpnOf va) leaf hl haddr
      acc hacc mxr do_sum ppn halign Q (hfill tlb htlb)) Φ)
  iframe Hc Htlb Hwords
  unfold PagingMode.bootPageWith
  iexact HΦ

/-- A successful bootstrap translation preserves the same path and
TLB consistency for the whole leaf. This covers instruction fetch, load,
store and the other accesses admitted by kernelAccess. -/
theorem PagingMode.swp_translateAddr_boot (m : PagingMode) [CurCtx]
    (cpu : CPU) (dq : DFrac) (c : MConf) (sie : Bool) (p : OwnedPath)
    (hok : m.SConfKpt (GF := GF) c (p.base m.rootLevel) sie)
    (va : BitVec 64) (hcanon : m.canonical va)
    (acc : MemoryAccessType mem_payload) (hacc : kernelAccess acc)
    (ppn : BitVec 44) (leaf : Nat) (hl : leaf ≤ m.rootLevel) (halign : pageAligned leaf ppn)
    (haddr : p.validTo (m.vpnOf va) leaf m.rootLevel)
    (Φ : Result (physaddr × page_based_mem_type × Unit) (ExceptionContext × Unit) → IProp GF) :
    confCells cpu dq .Supervisor c ∗ m.bootPage cpu p (m.vpnOf va) leaf ppn ∗
    (confCells cpu dq .Supervisor c -∗ m.bootPage cpu p (m.vpnOf va) leaf ppn -∗
      Φ (.Ok (physaddr.Physaddr (BitVec.setWidth 64
        (pagePpn leaf ppn (m.vpnOf va) ++ BitVec.extractLsb' 0 12 va)), .PBMT_PMA, ())))
    ⊢ swp cpu (translateAddr (virtaddr.Virtaddr va) acc .Supervisor) Φ :=
  m.swp_translateAddr_boot_with cpu dq c sie p hok va hcanon acc hacc ppn leaf hl halign haddr
    (fun tlb => bootRangeOk leaf m.rootLevel tlb (m.vpnOf va) ppn (p.addr (m.vpnOf va) leaf))
    (fun _ h => h _ (fun _ _ _ => rfl)) (fun _ h => h.fill) Φ

end MachCSL
