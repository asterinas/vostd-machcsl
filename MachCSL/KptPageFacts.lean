import MachCSL.KptPages
import MachCSL.PageMatch

/-! Compatibility of the mixed-size shared kernel table with both the
physical walker and the level-zero interface. A hit can refer to another
VPN inside the same leaf, even when the TLB index has not changed. -/

namespace MachCSL

open Sail LeanRV64D LeanRV64D.Functions

theorem PTree.wfKPages.wfPages {lvl : Nat} {t : PTree} (hw : t.wfKPages lvl) :
    t.wfPages lvl := by
  induction lvl generalizing t with
  | zero => exact t.wf_wfPages 0 hw
  | succ lvl ih =>
    intro i
    have h := hw i
    cases hk : t.kids i with
    | some c => rw [hk] at h; exact ⟨h.1, ih h.2⟩
    | none =>
      rw [hk] at h
      rcases h with hz | ⟨ppn, perm, a, d, he, ha⟩
      · exact Or.inl hz
      · exact Or.inr (he ▸ validPage_kLeaf _ ppn perm a d ha)

namespace PagingMode

theorem kptPpn_of_wf (m : PagingMode) (t : PTree) (vpn : BitVec m.vpnBits)
    (base : BitVec 44) (hw : t.wf m.rootLevel) {addr w : BitVec 64}
    (h : t.walk m.rootLevel vpn = some (addr, w)) :
    m.kptPpn t vpn base = base := by
  rw [kptPpn, PTree.leafLevel, t.pageLevel_eq_zero _ vpn hw h, pagePpn_zero]

theorem kptEntry_of_wf (m : PagingMode) (t : PTree) (vpn : BitVec m.vpnBits)
    (base : BitVec 44) (pte addr : BitVec 64) (hw : t.wf m.rootLevel) {w : BitVec 64}
    (h : t.walk m.rootLevel vpn = some (addr, w)) :
    m.kptEntry t vpn base pte addr = tlbEntryOf 0#16 vpn base pte addr := by
  rw [kptEntry, m.kptPpn_of_wf t vpn base hw h, PTree.leafLevel,
    t.pageLevel_eq_zero _ vpn hw h, pageEntry_zero]

theorem kptTlbOk_iff_tlbOk (m : PagingMode) (t : PTree) (tlb : Tlb) (hw : t.wf m.rootLevel) :
    m.kptTlbOk t tlb ↔ m.tlbOk t tlb := by
  constructor
  · intro hok i hi ent h
    obtain ⟨vpn, addr, ppn, perm, a, d, a', d', hh, ht, he⟩ := hok i hi ent h
    exact ⟨vpn, addr, ppn, perm, a, d, a', d', hh, ht,
      he.trans (m.kptEntry_of_wf t vpn ppn _ addr hw ht)⟩
  · intro hok i hi ent h
    obtain ⟨vpn, addr, ppn, perm, a, d, a', d', hh, ht, he⟩ := hok i hi ent h
    exact ⟨vpn, addr, ppn, perm, a, d, a', d', hh, ht,
      he.trans (m.kptEntry_of_wf t vpn ppn _ addr hw ht).symm⟩

/-- Updating just the cached A/D bits preserves the leaf size, masked
tag and physical base. -/
theorem kptTlbOk_setPte (m : PagingMode) (t : PTree) (tlb : Tlb) (hok : m.kptTlbOk t tlb)
    (i : Nat) (hi : i < 2 ^ 6) (ent : TLB_Entry) (hent : tlb[i] = some ent)
    (ppn : BitVec 44) (perm : KPerm) (a d a' d' : BitVec 1)
    (hpte : tlb_get_pte 8 ent = kLeaf ppn perm a d) :
    m.kptTlbOk t (vectorUpdate tlb i (some (tlb_set_pte (k_n := 8) ent (kLeaf ppn perm a' d')))) := by
  intro j hj ent' h
  rw [vectorUpdate, Vector.getElem_set! hj] at h
  split at h
  · rename_i heq
    subst heq
    obtain ⟨vpn, addr, base, k, atab, dtab, ac, dc, hh, ht, rfl⟩ := hok i hi ent hent
    rw [kptEntry, tlb_get_pte_pageEntry] at hpte
    obtain ⟨rfl, rfl⟩ := kLeaf_inj hpte
    refine ⟨vpn, addr, base, k, atab, dtab, a', d', hh, ht, ?_⟩
    rw [← Option.some.inj h]
    unfold tlb_set_pte
    rw [zext64_self]
    rfl
  · exact hok j hj ent' h

/-- The sign bit of a paged VPN is always above the level mask. -/
theorem pageEntry_tag (m : PagingMode) (level : Nat) (hl : level ≤ m.rootLevel)
    (vpn : BitVec m.vpnBits) (ppn : BitVec 44) (pte addr : BitVec 64) :
    let e := pageEntry level vpn ppn pte addr
    e.vpn = (BitVec.signExtend 47 vpn &&& ~~~e.levelMask) := by
  have hlt : level * 9 < m.vpnBits := by rw [vpnBits_eq]; omega
  intro e
  rw [BitVec.eq_of_getLsbD_eq_iff]
  intro i hi
  simp only [e, pageEntry, ones, sail_ones, BitVec.getLsbD_signExtend, BitVec.getLsbD_and,
    BitVec.getLsbD_not, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  by_cases hv : i < m.vpnBits
  · simp [hv]
  · have hm : ¬ i < level * 9 := by omega
    have hs : ¬ m.vpnBits - 1 < level * 9 := by omega
    have hw : m.vpnBits - 1 < m.vpnBits := by omega
    simp [hv, hm, BitVec.msb_eq_getLsbD_last, hs, hw]

/-- Different offsets from one leaf produce the same masked physical tag. -/
private theorem pageEntry_base (m : PagingMode) (level : Nat) (fill vpn : BitVec m.vpnBits)
    (base : BitVec 44) (pte addr : BitVec 64) :
    (pageEntry level fill (pagePpn level base fill) pte addr).ppn =
    (pageEntry level vpn (pagePpn level base vpn) pte addr).ppn := by
  rw [BitVec.eq_of_getLsbD_eq_iff]
  intro i hi
  simp only [pageEntry, pagePpn, ones, sail_ones, Nat.mul_comm level 9,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
  by_cases h : i < 9 * level <;> simp [h]

theorem kptEntry_hit_eq (m : PagingMode) (t : PTree) (fill vpn : BitVec m.vpnBits)
    (base : BitVec 44) (pte addr : BitVec 64)
    (h : match_TLB_Entry (m.kptEntry t fill base pte addr)
      0#16 0#14 (BitVec.signExtend 47 vpn) .S_Stage = true) :
    m.kptEntry t fill base pte addr = m.kptEntry t vpn base pte addr := by
  have hp := m.page_hit_path t fill vpn (m.kptPpn t fill base) pte addr h
  have hl : t.leafLevel m.rootLevel fill = t.leafLevel m.rootLevel vpn := by
    rw [PTree.leafLevel, PTree.leafLevel, hp]
  unfold kptEntry kptPpn at h ⊢
  rw [hl] at h ⊢
  let lvl := t.leafLevel m.rootLevel vpn
  let e := pageEntry lvl fill (pagePpn lvl base fill) pte addr
  let e' := pageEntry lvl vpn (pagePpn lvl base vpn) pte addr
  simp only [match_TLB_Entry, Bool.and_eq_true, beq_iff_eq] at h
  have htag : e.vpn = (BitVec.signExtend 47 vpn &&& ~~~e'.levelMask) := h.2.1
  have ht : e.vpn = e'.vpn :=
    htag.trans (m.pageEntry_tag lvl (t.pageLevel_le _ vpn) vpn (pagePpn lvl base vpn) pte addr).symm
  have hb := m.pageEntry_base lvl fill vpn base pte addr
  have he := congr (congrArg (fun tag ppn => { e with vpn := tag, ppn := ppn }) ht) hb
  exact he

/-- A hit on the actual hashed slot is a walk of the requested VPN,
including when the original fill used a different offset. -/
theorem kptTlbOk_hit_fields (m : PagingMode) (t : PTree) (tlb : Tlb) (hok : m.kptTlbOk t tlb)
    (vpn : BitVec m.vpnBits) (ent : TLB_Entry)
    (hget : tlb[tlbHash vpn]'(tlbHash_lt vpn) = some ent)
    (hmatch : match_TLB_Entry ent 0#16 0#14 (BitVec.signExtend 47 vpn) .S_Stage = true) :
    ∃ addr ppn perm a d ac dc,
      t.walk m.rootLevel vpn = some (addr, kLeaf ppn perm a d) ∧
      ent = m.kptEntry t vpn ppn (kLeaf ppn perm ac dc) addr ∧
      tlb_get_pte 8 ent = kLeaf ppn perm ac dc ∧
      ent.pteAddr = physaddr.Physaddr addr ∧
      tlb_get_ppn m.width ent vpn = m.kptPpn t vpn ppn := by
  obtain ⟨fill, addr, ppn, perm, a, d, ac, dc, _, hw, rfl⟩ := hok _ (tlbHash_lt vpn) ent hget
  have hp := m.page_hit_path t fill vpn (m.kptPpn t fill ppn) (kLeaf ppn perm ac dc) addr hmatch
  have he := m.kptEntry_hit_eq t fill vpn ppn (kLeaf ppn perm ac dc) addr hmatch
  rw [t.walk_of_path_eq _ _ _ hp] at hw
  refine ⟨addr, ppn, perm, a, d, ac, dc, hw, he, ?_⟩
  rw [he]
  unfold kptEntry kptPpn
  exact ⟨tlb_get_pte_pageEntry _ _ _ _ _, rfl,
    m.tlb_get_ppn_pageEntry _ (t.pageLevel_le _ vpn) vpn vpn ppn _ _⟩

end PagingMode
end MachCSL
