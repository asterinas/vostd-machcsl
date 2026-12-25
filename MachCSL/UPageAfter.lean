import MachCSL.UPageTranslate
import MachCSL.UByteFrame

/-! Re-establish the owned user table after translating through a normal
or large page. The tree shares a single leaf between all its subpages. -/

namespace MachCSL

variable [platform : Board] [TorRam]
open Sail LeanRV64D LeanRV64D.Functions

variable {n : Nat}

/-- Except at the slot being written, every word in the new tree
already occurred in the old one. -/
private theorem userPage_other {lvl : Nat} (t : PTree) (vpn : BitVec n) {addr w : BitVec 64}
    (hw : t.walk lvl vpn = some (addr, w)) (v : BitVec 64) {a b : BitVec 64}
    (h : (a,b) ∈ (t.setLeaf lvl vpn v).entries lvl) (hne : a ≠ addr) :
    (a,b) ∈ t.entries lvl := by
  induction lvl generalizing t with
  | zero =>
    have ha := (PTree.walk_addr 0 t _ _ _ hw).1
    simp only [PTree.slot] at ha
    simp only [PTree.setLeaf, PTree.setEnt, PTree.entries, PTree.ents_node, PTree.base_node,
      List.mem_map, Prod.mk.injEq] at h
    obtain ⟨j, -, rfl, rfl⟩ := h
    rw [ite_eq_right (show j ≠ vpnIdx vpn 0 by intro hj; subst j; exact hne ha)]
    exact PTree.self_mem_entries _ _ _
  | succ i ih =>
    cases hk : t.kids (vpnIdx vpn (i+1)) with
    | none =>
      have ha := (PTree.walk_addr (i+1) t _ _ _ hw).1
      simp only [PTree.slot, hk] at ha
      simp only [PTree.setLeaf, hk, PTree.setEnt, PTree.entries, PTree.ents_node, PTree.base_node,
        PTree.kids_node, List.mem_append] at h
      rcases h with h | h
      · simp only [List.mem_map, Prod.mk.injEq] at h
        obtain ⟨j, -, rfl, rfl⟩ := h
        rw [ite_eq_right (show j ≠ vpnIdx vpn (i+1) by intro hj; subst j; exact hne ha)]
        exact PTree.self_mem_entries _ _ _
      · rw [PTree.entries]
        exact List.mem_append_right _ h
    | some c =>
      simp only [PTree.walk, hk] at hw
      simp only [PTree.setLeaf, hk, PTree.setKid, PTree.entries, PTree.ents_node, PTree.base_node,
        PTree.kids_node, List.mem_append] at h
      rcases h with h | h
      · rw [PTree.entries]
        exact List.mem_append_left _ h
      · obtain ⟨j, hj, h⟩ := List.mem_flatMap.mp h
        by_cases heq : j = vpnIdx vpn (i+1)
        · subst j
          simp only [ite_true] at h
          exact PTree.kid_mem_entries i t c _ hk _ (ih c hw h)
        · rw [PTree.entries]
          apply List.mem_append_right
          apply List.mem_flatMap.mpr
          rw [ite_eq_right heq] at h
          exact ⟨j, hj, h⟩

private theorem entry_unique {l : List (BitVec 64 × BitVec 64)} (h : (l.map Prod.fst).Nodup)
    {a w v : BitVec 64} (hw : (a, w) ∈ l) (hv : (a, v) ∈ l) : w = v := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hw
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hv
  have hlen : i < (l.map Prod.fst).length := by
    rw [List.length_map]
    exact (List.getElem?_eq_some_iff.mp hi).1
  have he : i = j := (List.Nodup.getElem?_inj hlen h).mp (by simp [hi, hj])
  subst j
  exact (Prod.mk.inj (Option.some.inj (hi.symm.trans hj))).2

private theorem disjoint_pte {a addr : BitVec 64} (ha : pteAddrOk a)
    (had : pteAddrOk addr) (hne : a ≠ addr) (i : Nat) (hi : i < 8) :
    a + BitVec.ofNat 64 i ∉ ubWin addr 8 := by
  intro h
  obtain ⟨j, hj, heq⟩ := (ubWin_mem _ _ _).mp h
  apply hne
  apply BitVec.eq_of_toNat_eq
  have he := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at he
  have hmax : ramEnd ≤ 2^64 := bootRam_valid.fits
  simp only [pteAddrOk, inRam] at ha had
  omega

/-- Rewriting the full, aligned PTE changes exactly one entry of the
owned tree. Distinct page-table pages exclude a second copy of its slot. -/
theorem uwkTreeMem_setLeaf {mm : BMap} {lvl : Nat} {t : PTree}
    (hm : uwkTreeMem mm t lvl) (hn : t.pagesNodup lvl)
    (vpn : BitVec n) {addr w : BitVec 64} (hw : t.walk lvl vpn = some (addr,w))
    (v : BitVec 64) (hv : v ≠ 0#64) :
    uwkTreeMem (bmWrite mm addr 8 v) (t.setLeaf lvl vpn v) lvl := by
  intro a b h
  have had := (hm _ _ (PTree.walk_mem_entries _ t _ _ _ hw)).1
  by_cases he : a = addr
  · subst a
    have he' := PTree.walk_mem_entries lvl (t.setLeaf lvl vpn v) vpn addr v
      (PTree.walk_setLeaf_self _ t vpn v hv _ _ hw)
    have hb := entry_unique (PTree.entries_addr_nodup lvl _ (PTree.pagesNodup_setLeaf _ t _ _ hn)) h he'
    subst b
    exact ⟨had, bmRead_of_bytes _ _ _ _ (bmWrite_at _ _ _ _ (by decide))⟩
  · obtain ⟨ha, hr⟩ := hm _ _ (userPage_other t vpn hw v h he)
    refine ⟨ha, bmRead_of_bytes _ _ _ _ ?_⟩
    intro j hj
    rw [bmWrite_other _ _ _ _ _ (disjoint_pte ha had he j hj)]
    exact bmRead_spec _ _ _ _ hr j hj

private theorem userPage_bits {w v : BitVec 64} (hinv : uwkInv w = false)
    (hnl : pte_is_non_leaf (uwkFl w) = false) (had : pteAD w v) :
    v.getLsbD 0 = true ∧ v &&& 0xE#64 ≠ 0#64 := by
  have hv : _get_PTE_Flags_V (uwkFl w) ≠ 0#1 := by
    intro hz
    simp [uwkInv, hz] at hinv
  have hbits : ∀ (f : BitVec 8) (a d : BitVec 1),
      _get_PTE_Flags_V f ≠ 0#1 → pte_is_non_leaf f = false →
      let g := _update_PTE_Flags_D (_update_PTE_Flags_A f a) d
      g.getLsbD 0 = true ∧ g &&& 0xE#8 ≠ 0#8 := by
    decide +kernel
  obtain ⟨a, d, rfl⟩ := had
  have hb : let g := BitVec.extractLsb' 0 8 (pteSetAD w a d)
            g.getLsbD 0 = true ∧ g &&& 0xE#8 ≠ 0#8 := by
    change let g := Sail.BitVec.extractLsb (pteSetAD w a d) 7 0
           g.getLsbD 0 = true ∧ g &&& 0xE#8 ≠ 0#8
    rw [flags_of_pteSetAD]
    exact hbits _ a d hv hnl
  constructor
  · simpa using hb.1
  · intro h
    exact hb.2 (by
      have hc := congrArg (BitVec.extractLsb' 0 8) h
      rw [BitVec.extractLsb'_and] at hc
      exact hc)

private theorem wfUserPages_setLeaf {lvl : Nat} {t : PTree} (hwf : t.wfUserPages lvl)
    (vpn : BitVec n) (v : BitVec 64) (hv : v.getLsbD 0 = true ∧ v &&& 0xE#64 ≠ 0#64) :
    (t.setLeaf lvl vpn v).wfUserPages lvl := by
  induction lvl generalizing t with
  | zero =>
    intro j
    have hj := hwf j
    simp only [PTree.setLeaf, PTree.setEnt, PTree.kids_node, PTree.ents_node]
    split
    · exact ⟨hj.1, Or.inr hv⟩
    · exact hj
  | succ i ih =>
    intro j
    have hj := hwf j
    cases hk : t.kids (vpnIdx vpn (i+1)) with
    | none =>
      simp only [PTree.setLeaf, hk, PTree.setEnt, PTree.kids_node, PTree.ents_node]
      by_cases he : j = vpnIdx vpn (i+1)
      · subst j
        simp only [hk, ite_true]
        exact Or.inr hv
      · rw [ite_eq_right he]
        exact hj
    | some c =>
      simp only [PTree.setLeaf, hk, PTree.setKid, PTree.kids_node, PTree.ents_node]
      by_cases he : j = vpnIdx vpn (i+1)
      · subst j
        rw [hk] at hj
        simp only [ite_true, PTree.base_setLeaf]
        exact ⟨hj.1, ih hj.2⟩
      · rw [ite_eq_right he]
        exact hj

/-- The next translation may reuse the same SATP root and a coherent
table and TLB. After a write the new tree is exactly the original tree
with the single A/D variant at the visited slot. -/
theorem PagingMode.userPagePost_preserves (m : PagingMode)
    (s next : UWSt) (tlb : Tlb) (ht : s.file .tlb = tlb)
    (t : PTree) (hok : m.userPageTlbOk t tlb) (hwf : t.wfUserPages m.rootLevel)
    (hm : uwkTreeMem s.mm t m.rootLevel) (hn : t.pagesNodup m.rootLevel)
    (vpn : BitVec m.vpnBits) (addr w : BitVec 64)
    (hw : t.walk m.rootLevel vpn = some (addr, w)) (hinv : uwkInv w = false)
    (acc : MemoryAccessType mem_payload) (hpost : m.userPagePost t tlb vpn addr w acc s next) :
    next.file .satp = s.file .satp ∧ ∃ t' : PTree,
      (t' = t ∨ ∃ v, pteAD w v ∧ t' = t.setLeaf m.rootLevel vpn v) ∧
      t'.base = t.base ∧ t'.pagesNodup m.rootLevel ∧ t'.wfUserPages m.rootLevel ∧
      uwkTreeMem next.mm t' m.rootLevel ∧ m.userPageTlbOk t' (next.file .tlb) := by
  rcases hpost with rfl | ⟨po, _, had, rfl, hf⟩
  · rw [ht]
    exact ⟨rfl, t, Or.inl rfl, rfl, hn, hwf, hm, hok⟩
  cases po with
  | none => exact ⟨rfl, t, Or.inl rfl, rfl, hn, hwf, hm, hf⟩
  | some v =>
    change pteAD w v at had
    have hv := userPage_bits hinv (t.wfUserPages_leaf hwf vpn hw) had
    have hv0 : v ≠ 0#64 := by
      intro he
      rw [he] at hv
      exact absurd hv.1 (by decide)
    exact ⟨rfl, t.setLeaf m.rootLevel vpn v, Or.inr ⟨v, had, rfl⟩,
      PTree.base_setLeaf _ _ _ _, PTree.pagesNodup_setLeaf _ _ _ _ hn,
      wfUserPages_setLeaf hwf vpn v hv, uwkTreeMem_setLeaf hm hn vpn hw v hv0, hf⟩

end MachCSL
