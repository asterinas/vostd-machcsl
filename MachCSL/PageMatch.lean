import MachCSL.Superpage

/-! Matching a masked S-stage TLB tag fixes exactly the indices the
walk inspected. The remaining indices contribute to the physical
address and may differ between two hits. -/

namespace MachCSL

open Sail LeanRV64D LeanRV64D.Functions

variable {n : Nat}

theorem PTree.pageLevel_le (lvl : Nat) (t : PTree) (vpn : BitVec n) :
    lvl + 1 - (t.path lvl vpn).length ≤ lvl := by
  have h := List.length_pos_iff.mpr (t.path_ne_nil lvl vpn)
  omega

theorem PTree.pageLevel_eq_zero (lvl : Nat) (t : PTree) (vpn : BitVec n) (hw : t.wf lvl)
    {addr w : BitVec 64} (h : t.walk lvl vpn = some (addr, w)) :
    lvl + 1 - (t.path lvl vpn).length = 0 := by
  induction lvl generalizing t with
  | zero => rfl
  | succ lvl ih =>
    obtain ⟨c, hk, _, hc, hc'⟩ := walk_succ_some lvl t vpn _ _ hw h
    simpa only [path, hk, List.length_cons, Nat.succ_sub_succ_eq_sub] using ih c hc hc'

/-- A/D maintenance writes one word without altering any path. -/
theorem PTree.path_setLeaf (lvl : Nat) (t : PTree) (vpn other : BitVec n) (v : BitVec 64) :
    (t.setLeaf lvl vpn v).path lvl other = t.path lvl other := by
  induction lvl generalizing t with
  | zero => rfl
  | succ lvl ih =>
    rw [setLeaf]
    cases hk : t.kids (vpnIdx vpn (lvl+1)) with
    | none => simp only [path, setEnt, kids_node]
    | some c =>
      by_cases he : vpnIdx other (lvl+1) = vpnIdx vpn (lvl+1)
      · simp only [path, setKid, kids_node, he, hk, ite_true, ih]
      · simp only [path, setKid, kids_node, ite_eq_right he]

/-- Agreement on indices down to and including the first leaf suffices
for the same walk, even in a tree mixing several page sizes. -/
theorem PTree.path_eq_of_vpnIdx (lvl : Nat) (t : PTree) (fill vpn : BitVec n)
    (h : ∀ i, lvl + 1 - (t.path lvl fill).length ≤ i → i ≤ lvl →
      vpnIdx fill i = vpnIdx vpn i) :
    t.path lvl fill = t.path lvl vpn := by
  induction lvl generalizing t with
  | zero => simp only [path, h 0 (t.pageLevel_le 0 fill) (by omega)]
  | succ lvl ih =>
    have he := h (lvl+1) (t.pageLevel_le _ fill) (by omega)
    rw [path, path, ← he]
    cases hk : t.kids (vpnIdx fill (lvl+1)) with
    | none => rfl
    | some c =>
      simp only [List.cons.injEq, true_and]
      apply ih
      simp only [path, hk, List.length_cons, Nat.succ_sub_succ_eq_sub] at h
      exact fun i hi hi' => h i hi (by omega)

/-- Sign extension to Sail's 47-bit tag leaves all VPN bits used in
the walk unchanged. No assumptions on ASID or permissions are needed. -/
theorem PagingMode.page_tag_path (m : PagingMode) (t : PTree) (fill vpn : BitVec m.vpnBits)
    (ppn : BitVec 44) (pte addr : BitVec 64)
    (h : let e := pageEntry (m.rootLevel + 1 - (t.path m.rootLevel fill).length) fill ppn pte addr
         e.vpn = (BitVec.signExtend 47 vpn &&& ~~~e.levelMask)) :
    t.path m.rootLevel fill = t.path m.rootLevel vpn := by
  apply PTree.path_eq_of_vpnIdx
  intro i hlow hhigh
  rw [BitVec.eq_of_getLsbD_eq_iff]
  intro j hj
  have hi : i * 9 + j < m.vpnBits := by rw [vpnBits_eq]; omega
  have h47 : i * 9 + j < 47 := by have := m.vpnBits_le; omega
  have hm : ¬ i * 9 + j < (m.rootLevel + 1 - (t.path m.rootLevel fill).length) * 9 := by omega
  have he := congrArg (fun tag : BitVec 47 => tag.getLsbD (i * 9 + j)) h
  simp only [pageEntry, ones, sail_ones, BitVec.getLsbD_signExtend, BitVec.getLsbD_and,
    BitVec.getLsbD_not, BitVec.getLsbD_setWidth, hi, h47, hm, ite_true, decide_true,
    decide_false, Bool.true_and, Bool.false_and, Bool.not_false, Bool.and_true] at he
  simpa only [vpnIdx, BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and] using he

theorem PagingMode.page_hit_path_global (m : PagingMode) (t : PTree) (fill vpn : BitVec m.vpnBits)
    (ppn : BitVec 44) (pte addr : BitVec 64) (g : Bool)
    (h : match_TLB_Entry { pageEntry (m.rootLevel + 1 - (t.path m.rootLevel fill).length)
      fill ppn pte addr with global := g } 0#16 0#14 (BitVec.signExtend 47 vpn) .S_Stage = true) :
    t.path m.rootLevel fill = t.path m.rootLevel vpn := by
  apply m.page_tag_path t fill vpn ppn pte addr
  simp only [match_TLB_Entry, Bool.and_eq_true, beq_iff_eq] at h
  exact h.2.1

theorem PagingMode.page_hit_path (m : PagingMode) (t : PTree) (fill vpn : BitVec m.vpnBits)
    (ppn : BitVec 44) (pte addr : BitVec 64)
    (h : match_TLB_Entry (pageEntry (m.rootLevel + 1 - (t.path m.rootLevel fill).length)
      fill ppn pte addr) 0#16 0#14 (BitVec.signExtend 47 vpn) .S_Stage = true) :
    t.path m.rootLevel fill = t.path m.rootLevel vpn :=
  m.page_hit_path_global t fill vpn ppn pte addr false h

/-- A standard RX or RW kernel leaf satisfies the supervisor walker at
any level where its base is aligned, independently of the A/D bits. -/
theorem validPage_kLeaf (lvl : Nat) (ppn : BitVec 44) (perm : KPerm) (a d : BitVec 1)
    (ha : pageAligned lvl ppn) : validPage lvl (kLeaf ppn perm a d) = true := by
  have hp : ptePpn (kLeaf ppn perm a d) = ppn := ppn_of_kLeaf _ _ _ _
  have hm : kLeaf ppn perm a d &&& 0xffc0000000000030#64 = 0#64 := by
    rw [BitVec.eq_of_getLsbD_eq_iff]
    intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases h : (0xffc0000000000030#64).getLsbD i = true
    · have hmask : ∀ j : Fin 64, (0xffc0000000000030#64).getLsbD j.val = true →
          j.val = 4 ∨ j.val = 5 ∨ 54 ≤ j.val := by decide +kernel
      rw [h, Bool.and_true]
      rcases hmask ⟨i, hi⟩ h with he | he | he
      · change i = 4 at he
        subst i
        have hu := (kLeaf_flag_bits perm a d).2.1
        rw [← flags_of_kLeaf ppn] at hu
        have hh := congrArg (fun x : BitVec 1 => x.getLsbD 0) hu
        simpa [_get_PTE_Flags_U, Sail.BitVec.extractLsb, BitVec.extractLsb] using hh
      · change i = 5 at he
        subst i
        have hg := (kLeaf_flag_bits perm a d).2.2.1
        rw [← flags_of_kLeaf ppn] at hg
        have hh := congrArg (fun x : BitVec 1 => x.getLsbD 0) hg
        simpa [_get_PTE_Flags_G, Sail.BitVec.extractLsb, BitVec.extractLsb] using hh
      · change 54 ≤ i at he
        have hx : BitVec.extractLsb' 54 10 (kLeaf ppn perm a d) = 0#10 := ext_of_kLeaf _ _ _ _
        have hh := congrArg (fun x : BitVec 10 => x.getLsbD (i-54)) hx
        simpa [show i-54 < 10 by omega, Nat.add_sub_of_le he] using hh
    · simp [h]
  unfold validPage uwkInv uwkFl uwkExt
  rw [hp, hm, flags_of_kLeaf, ext_of_kLeaf]
  simp only [ha, decide_true, Bool.and_true]
  clear hp hm
  cases perm <;> revert a d <;> decide +kernel

/-- Every original 4 KiB kernel tree remains a valid mixed-size tree. -/
theorem PTree.wf_wfPages : ∀ (lvl : Nat) (t : PTree), t.wf lvl → t.wfPages lvl
  | 0, t, h => fun i => ⟨(h i).1, by
      rcases (h i).2 with h0 | ⟨ppn, perm, a, d, he⟩
      · exact Or.inl h0
      · rw [he]
        exact Or.inr (validPage_kLeaf 0 ppn perm a d (by simp [pageAligned]))⟩
  | lvl+1, t, h => fun i => by
      have hi := h i
      cases hk : t.kids i with
      | none => rw [hk] at hi; exact Or.inl hi
      | some c => rw [hk] at hi; exact ⟨hi.1, PTree.wf_wfPages lvl c hi.2⟩

end MachCSL
