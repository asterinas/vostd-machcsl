import MachCSL.WpBootPage

/-! Disjoint bootstrap leaves may share a TLB and a context token.
A hit after a fill agrees with every index above the filling leaf,
even when the two leaves have different levels and the hashes collide. -/

namespace MachCSL

open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode Std
open Sail LeanRV64D LeanRV64D.Functions

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

/-- A successful hit fixes all indices from the leaf up to the root. -/
theorem PagingMode.page_hit_indices (m : PagingMode) {leaf : Nat}
    {fill vpn : BitVec m.vpnBits} {ppn : BitVec 44} {pte addr : BitVec 64}
    (h : match_TLB_Entry (pageEntry leaf fill ppn pte addr)
      0#16 0#14 (BitVec.signExtend 47 vpn) .S_Stage = true) :
    sameLeafIndices leaf m.rootLevel fill vpn := by
  simp only [match_TLB_Entry, Bool.and_eq_true, beq_iff_eq] at h
  intro i hlow hhigh
  rw [BitVec.eq_of_getLsbD_eq_iff]
  intro j hj
  have hi : i * 9 + j < m.vpnBits := by rw [vpnBits_eq]; omega
  have h47 : i * 9 + j < 47 := by have := m.vpnBits_le; omega
  have hm : ¬ i * 9 + j < leaf * 9 := by omega
  have he := congrArg (fun tag : BitVec 47 => tag.getLsbD (i * 9 + j)) h.2.1
  simp only [pageEntry, ones, sail_ones, BitVec.getLsbD_signExtend, BitVec.getLsbD_and,
    BitVec.getLsbD_not, BitVec.getLsbD_setWidth, hi, h47, hm, ite_true, decide_true,
    decide_false, Bool.true_and, Bool.false_and, Bool.not_false, Bool.and_true] at he
  simpa only [vpnIdx, BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and] using he

/-- Updating a colliding slot cannot create a matching entry for a
different range. The fresh entry may cache any PPN, PTE or PTE address. -/
theorem bootRangeOk.fill_other {m : PagingMode} {leaf : Nat} {tlb : Tlb}
    {vpn : BitVec m.vpnBits} {ppn : BitVec 44} {addr : BitVec 64}
    (hok : bootRangeOk leaf m.rootLevel tlb vpn ppn addr)
    {level : Nat} {fill : BitVec m.vpnBits} {base : BitVec 44} {pte a : BitVec 64}
    (hd : ∃ i, leaf ≤ i ∧ level ≤ i ∧ i ≤ m.rootLevel ∧ vpnIdx vpn i ≠ vpnIdx fill i) :
    bootRangeOk leaf m.rootLevel (vectorUpdate tlb (tlbHash fill)
      (some (pageEntry level fill base pte a))) vpn ppn addr := by
  intro other hidx ent hget hmatch
  rw [vectorUpdate, Vector.getElem_set! (tlbHash_lt other)] at hget
  split at hget
  · obtain rfl := Option.some.inj hget
    obtain ⟨i, hi, hj, hk, hne⟩ := hd
    exact (hne ((hidx i hi hk).trans (m.page_hit_indices hmatch i hj hk).symm)).elim
  · exact hok other hidx ent hget hmatch

/-- A bootstrap path at one representative VPN. -/
structure BootMapping (m : PagingMode) where
  path : OwnedPath
  vpn : BitVec m.vpnBits
  leaf : Nat
  ppn : BitVec 44

namespace BootMapping

variable {m : PagingMode}

def ok (a : BootMapping m) (tlb : Tlb) : Prop :=
  bootRangeOk a.leaf m.rootLevel tlb a.vpn a.ppn (a.path.addr a.vpn a.leaf)

def Disjoint (a b : BootMapping m) : Prop :=
  ∃ i, a.leaf ≤ i ∧ b.leaf ≤ i ∧ i ≤ m.rootLevel ∧ vpnIdx a.vpn i ≠ vpnIdx b.vpn i

theorem Disjoint.symm {a b : BootMapping m} (h : a.Disjoint b) : b.Disjoint a := by
  obtain ⟨i, ha, hb, hi, hne⟩ := h
  exact ⟨i, hb, ha, hi, Ne.symm hne⟩

def words [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx] (a : BootMapping m) : IProp GF := iprop%
  a.path.ptrsTo a.vpn a.leaf m.rootLevel ∗
  bytesPointsTo (a.path.addr a.vpn a.leaf) 8 (a.path.frac a.leaf) (bootLeaf a.ppn)

/-- Inserting a translation at any VPN in the first range leaves both
ranges coherent. -/
theorem fill {a b : BootMapping m} {tlb : Tlb} (h : a.ok tlb ∧ b.ok tlb)
    {v : BitVec m.vpnBits} (hi : sameLeafIndices a.leaf m.rootLevel a.vpn v)
    (hd : a.Disjoint b) :
    let tlb' := vectorUpdate tlb (tlbHash v)
      (some (pageEntry a.leaf v (pagePpn a.leaf a.ppn v) (bootLeaf a.ppn)
        (a.path.addr a.vpn a.leaf)))
    a.ok tlb' ∧ b.ok tlb' := by
  constructor
  · intro other hidx ent hget hm
    rw [vectorUpdate, Vector.getElem_set! (tlbHash_lt other)] at hget
    split at hget
    · exact ⟨v, (Option.some.inj hget).symm⟩
    · exact h.1 other hidx ent hget hm
  · apply bootRangeOk.fill_other (m := m) h.2
    obtain ⟨i, ha, hb, hj, hne⟩ := hd
    exact ⟨i, hb, ha, hj, fun he => hne ((hi i ha hj).trans he.symm)⟩

/-- On a hit outside both active root slots, retain a caller's
additional property. A bootstrap can for example exclude stale
translations for a future mapping without requiring an empty TLB. -/
def Tracked (a b : BootMapping m) (other : BitVec m.vpnBits → TLB_Entry → Prop) (tlb : Tlb) : Prop :=
  (a.ok tlb ∧ b.ok tlb) ∧
    ∀ (q : BitVec m.vpnBits) ent, tlb[tlbHash q]'(tlbHash_lt q) = some ent →
      match_TLB_Entry ent 0#16 0#14 (BitVec.signExtend 47 q) .S_Stage = true →
      vpnIdx q m.rootLevel ≠ vpnIdx a.vpn m.rootLevel →
      vpnIdx q m.rootLevel ≠ vpnIdx b.vpn m.rootLevel → other q ent

theorem tracked_unrestricted (a b : BootMapping m) (tlb : Tlb) :
    a.Tracked b (fun _ _ => True) tlb ↔ a.ok tlb ∧ b.ok tlb :=
  ⟨And.left,fun h => ⟨h,fun _ _ _ _ _ _ => trivial⟩⟩

variable {a b : BootMapping m} {other : BitVec m.vpnBits → TLB_Entry → Prop} {tlb : Tlb}

theorem Tracked.swap (h : a.Tracked b other tlb) : b.Tracked a other tlb :=
  ⟨h.1.symm,fun q e hit hm hb ha => h.2 q e hit hm ha hb⟩

theorem Tracked.fill (h : a.Tracked b other tlb)
    {v : BitVec m.vpnBits} (hi : sameLeafIndices a.leaf m.rootLevel a.vpn v)
    (hd : a.Disjoint b) :
    a.Tracked b other (vectorUpdate tlb (tlbHash v)
      (some (pageEntry a.leaf v (pagePpn a.leaf a.ppn v) (bootLeaf a.ppn)
        (a.path.addr a.vpn a.leaf)))) := by
  refine ⟨BootMapping.fill h.1 hi hd,?_⟩
  intro q e hit hm ha hb
  rw [vectorUpdate,Vector.getElem_set! (tlbHash_lt q)] at hit
  split at hit
  · obtain rfl := Option.some.inj hit
    obtain ⟨i,ha',_,bound,_⟩ := hd
    have le := Nat.le_trans ha' bound
    exact (ha ((m.page_hit_indices hm _ le (Nat.le_refl _)).symm.trans
      (hi _ le (Nat.le_refl _)).symm)).elim
  exact h.2 q e hit hm ha hb

end BootMapping

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

/-- Only the first path is owned. The second range is tracked so its
path can be supplied later without requiring a fence or an empty TLB. -/
def PagingMode.bootGuard (m : PagingMode) (cpu : CPU) (a b : BootMapping m)
    (other : BitVec m.vpnBits → TLB_Entry → Prop := fun _ _ => True) : IProp GF := iprop%
  ctxTok cpu curCtx ∗ a.words ∗
  ∃ tlb : Tlb, Register.tlb ↦ᵣ[cpu] tlb ∗ ⌜a.Tracked b other tlb⌝

/-- The two paths share one token and one concrete TLB. -/
def PagingMode.bootDual (m : PagingMode) (cpu : CPU) (a b : BootMapping m)
    (other : BitVec m.vpnBits → TLB_Entry → Prop := fun _ _ => True) : IProp GF := iprop%
  ctxTok cpu curCtx ∗ a.words ∗ b.words ∗
  ∃ tlb : Tlb, Register.tlb ↦ᵣ[cpu] tlb ∗ ⌜a.Tracked b other tlb⌝

theorem PagingMode.bootGuard_token (m : PagingMode) {other : BitVec m.vpnBits → TLB_Entry → Prop}
    (cpu : CPU) (a b : BootMapping m) :
    m.bootGuard (GF := GF) cpu a b other ⊢ ctxTok cpu curCtx ∗ (ctxTok cpu curCtx -∗ m.bootGuard cpu a b other) := by
  unfold bootGuard
  iintro ⟨Ht, Hrest⟩
  iframe Ht
  iintro Ht
  iframe Ht Hrest

theorem PagingMode.bootDual_token (m : PagingMode) {other : BitVec m.vpnBits → TLB_Entry → Prop}
    (cpu : CPU) (a b : BootMapping m) :
    m.bootDual (GF := GF) cpu a b other ⊢ ctxTok cpu curCtx ∗ (ctxTok cpu curCtx -∗ m.bootDual cpu a b other) := by
  unfold bootDual
  iintro ⟨Ht, Hrest⟩
  iframe Ht
  iintro Ht
  iframe Ht Hrest

theorem PagingMode.bootDual_intro (m : PagingMode) {other : BitVec m.vpnBits → TLB_Entry → Prop}
    (cpu : CPU) (a b : BootMapping m) :
    m.bootGuard cpu a b other ∗ b.words ⊢ m.bootDual (GF := GF) cpu a b other := by
  unfold bootGuard bootDual
  iintro ⟨⟨Ht, Ha, Htlb⟩, Hb⟩
  iframe Ht Ha Hb Htlb

theorem PagingMode.bootDual_open (m : PagingMode) {other : BitVec m.vpnBits → TLB_Entry → Prop}
    (cpu : CPU) (a b : BootMapping m) :
    m.bootDual (GF := GF) cpu a b other ⊢ m.bootGuard cpu a b other ∗ b.words := by
  unfold bootGuard bootDual
  iintro ⟨Ht, Ha, Hb, Htlb⟩
  iframe Ht Ha Hb Htlb

theorem PagingMode.bootDual_swap (m : PagingMode) {other : BitVec m.vpnBits → TLB_Entry → Prop}
    (cpu : CPU) (a b : BootMapping m) :
    m.bootDual (GF := GF) cpu a b other ⊢ m.bootDual cpu b a other := by
  unfold bootDual
  iintro ⟨Ht, Ha, Hb, %tlb, Htlb, %h⟩
  iframe Ht Ha Hb
  iexists tlb
  iframe Htlb
  ipureintro
  exact h.swap

variable [TorRam]

/-- Translate through the first mapping while tracking hits for the
second. Each access may choose a different subpage within the leaf. -/
theorem PagingMode.swp_translateAddr_bootGuard (m : PagingMode)
    {other : BitVec m.vpnBits → TLB_Entry → Prop}
    (cpu : CPU) (dq : DFrac) (c : MConf) (sie : Bool) (a b : BootMapping m)
    (hok : m.SConfKpt (GF := GF) c (a.path.base m.rootLevel) sie)
    (va : BitVec 64) (hcanon : m.canonical va)
    (acc : MemoryAccessType mem_payload) (hacc : kernelAccess acc)
    (hl : a.leaf ≤ m.rootLevel) (halign : pageAligned a.leaf a.ppn)
    (haddr : a.path.validTo a.vpn a.leaf m.rootLevel)
    (hi : sameLeafIndices a.leaf m.rootLevel a.vpn (m.vpnOf va))
    (hd : a.Disjoint b)
    (Φ : Result (physaddr × page_based_mem_type × Unit) (ExceptionContext × Unit) → IProp GF) :
    confCells cpu dq .Supervisor c ∗ m.bootGuard cpu a b other ∗
    (confCells cpu dq .Supervisor c -∗ m.bootGuard cpu a b other -∗
      Φ (.Ok (.Physaddr (paOf (pagePpn a.leaf a.ppn (m.vpnOf va)) va), .PBMT_PMA, ())))
    ⊢ swp cpu (translateAddr (.Virtaddr va) acc .Supervisor) Φ := by
  have ha : a.path.addr a.vpn a.leaf = a.path.addr (m.vpnOf va) a.leaf := by
    rw [OwnedPath.addr, OwnedPath.addr, hi _ (Nat.le_refl _) hl]
  have hv : a.path.validTo (m.vpnOf va) a.leaf m.rootLevel := by
    intro i h1 h2
    unfold OwnedPath.addr
    rw [← hi i h1 h2]
    exact haddr i h1 h2
  have ht := m.swp_translateAddr_boot_with cpu dq c sie a.path hok va hcanon acc hacc
    a.ppn a.leaf hl halign hv (a.Tracked b other)
    (by intro tlb h; rw [← ha]; exact h.1.1 _ hi)
    (by intro tlb h; rw [← ha]; exact h.fill hi hd) Φ
  unfold bootGuard BootMapping.words paOf
  rw [a.path.ptrsTo_eq_of_indices hi, ha]
  unfold PagingMode.bootPageWith OwnedPath.bootWords at ht
  iintro ⟨Hc, ⟨Ht, Ha, Htlb⟩, HΦ⟩
  iapply ht
  iframe Hc
  isplitl [Ht Ha Htlb]
  · iframe Ht Ha Htlb
  iintro Hc ⟨⟨Ht, Ha⟩, Htlb⟩
  iapply HΦ $$ Hc [Ht Ha Htlb]
  iframe Ht Ha Htlb

theorem PagingMode.swp_translateAddr_bootDual_left (m : PagingMode)
    {other : BitVec m.vpnBits → TLB_Entry → Prop}
    (cpu : CPU) (dq : DFrac) (c : MConf) (sie : Bool) (a b : BootMapping m)
    (hok : m.SConfKpt (GF := GF) c (a.path.base m.rootLevel) sie)
    (va : BitVec 64) (hcanon : m.canonical va)
    (acc : MemoryAccessType mem_payload) (hacc : kernelAccess acc)
    (hl : a.leaf ≤ m.rootLevel) (halign : pageAligned a.leaf a.ppn)
    (haddr : a.path.validTo a.vpn a.leaf m.rootLevel)
    (hi : sameLeafIndices a.leaf m.rootLevel a.vpn (m.vpnOf va))
    (hd : a.Disjoint b)
    (Φ : Result (physaddr × page_based_mem_type × Unit) (ExceptionContext × Unit) → IProp GF) :
    confCells cpu dq .Supervisor c ∗ m.bootDual cpu a b other ∗
    (confCells cpu dq .Supervisor c -∗ m.bootDual cpu a b other -∗
      Φ (.Ok (.Physaddr (paOf (pagePpn a.leaf a.ppn (m.vpnOf va)) va), .PBMT_PMA, ())))
    ⊢ swp cpu (translateAddr (.Virtaddr va) acc .Supervisor) Φ := by
  iintro ⟨Hc, Hdual, HΦ⟩
  icases m.bootDual_open (other := other) cpu a b $$ Hdual with ⟨Hg, Hb⟩
  iapply (m.swp_translateAddr_bootGuard (other := other) cpu dq c sie a b hok va hcanon acc hacc hl halign haddr hi hd)
  iframe Hc Hg
  iintro Hc Hg
  iapply HΦ $$ Hc [Hg Hb]
  iapply m.bootDual_intro (other := other) cpu a b
  iframe Hg Hb

theorem PagingMode.swp_translateAddr_bootDual_right (m : PagingMode)
    {other : BitVec m.vpnBits → TLB_Entry → Prop}
    (cpu : CPU) (dq : DFrac) (c : MConf) (sie : Bool) (a b : BootMapping m)
    (hok : m.SConfKpt (GF := GF) c (b.path.base m.rootLevel) sie)
    (va : BitVec 64) (hcanon : m.canonical va)
    (acc : MemoryAccessType mem_payload) (hacc : kernelAccess acc)
    (hl : b.leaf ≤ m.rootLevel) (halign : pageAligned b.leaf b.ppn)
    (haddr : b.path.validTo b.vpn b.leaf m.rootLevel)
    (hi : sameLeafIndices b.leaf m.rootLevel b.vpn (m.vpnOf va))
    (hd : a.Disjoint b)
    (Φ : Result (physaddr × page_based_mem_type × Unit) (ExceptionContext × Unit) → IProp GF) :
    confCells cpu dq .Supervisor c ∗ m.bootDual cpu a b other ∗
    (confCells cpu dq .Supervisor c -∗ m.bootDual cpu a b other -∗
      Φ (.Ok (.Physaddr (paOf (pagePpn b.leaf b.ppn (m.vpnOf va)) va), .PBMT_PMA, ())))
    ⊢ swp cpu (translateAddr (.Virtaddr va) acc .Supervisor) Φ := by
  iintro ⟨Hc, Hdual, HΦ⟩
  ihave Hswap := m.bootDual_swap (other := other) cpu a b $$ Hdual
  iapply (m.swp_translateAddr_bootDual_left (other := other) cpu dq c sie b a hok va hcanon acc hacc hl halign haddr hi hd.symm)
  iframe Hc Hswap
  iintro Hc Hswap
  iapply HΦ $$ Hc [Hswap]
  iapply m.bootDual_swap (other := other) cpu b a $$ Hswap

end MachCSL
