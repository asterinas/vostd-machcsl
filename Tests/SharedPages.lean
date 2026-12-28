import MachCSL.Reference
import MachCSL.KptPageFacts

/-! A single Sv39 tree has a high-half 1 GiB leaf at the root, a 2 MiB
leaf one level down, and a 4 KiB mapping in the adjacent subtree. -/

namespace Tests.SharedPages

open MachCSL Sail LeanRV64D LeanRV64D.Functions

private def bottom : PTree :=
  .node 0x80003 (fun i => if i = 4 then kLeaf 0x80711 .rw 0 0 else 0) (fun _ => none)

private def middle : PTree :=
  .node 0x80002
    (fun i => if i = 3 then kPtr bottom.base else if i = 2 then kLeaf 0x80400 .rx 0 0 else 0)
    (fun i => if i = 3 then some bottom else none)

private def tree : PTree :=
  .node 0x80001
    (fun i => if i = 1 then kPtr middle.base else if i = 511 then kLeaf 0x40000 .rw 1 0 else 0)
    (fun i => if i = 1 then some middle else none)

private theorem bottom_wf : bottom.wfKPages 0 := by
  intro i
  refine ⟨rfl, ?_⟩
  by_cases h : i = 4
  · subst i
    exact Or.inr ⟨0x80711, .rw, 0, 0, rfl⟩
  · exact Or.inl (ite_eq_right h)

private theorem middle_wf : middle.wfKPages 1 := by
  intro i
  by_cases h : i = 3
  · subst i
    exact ⟨rfl, bottom_wf⟩
  · simp only [middle, PTree.kids_node, PTree.ents_node, ite_eq_right h]
    by_cases h' : i = 2
    · subst i
      exact Or.inr ⟨0x80400, .rx, 0, 0, rfl, by decide +kernel⟩
    · exact Or.inl (ite_eq_right h')

theorem mixed_wf : tree.wfKPages 2 := by
  intro i
  by_cases h : i = 1
  · subst i
    exact ⟨rfl, middle_wf⟩
  · simp only [tree, PTree.kids_node, PTree.ents_node, ite_eq_right h]
    by_cases h' : i = 511
    · subst i
      exact Or.inr ⟨0x40000, .rw, 1, 0, rfl, by decide +kernel⟩
    · exact Or.inl (ite_eq_right h')

example : tree.wfPages 2 := mixed_wf.wfPages

private abbrev mode := PagingMode.sv39

/-- The high tag is sign-extended and masks exactly eighteen VPN bits. -/
example :
    tree.walk 2 0x7fd4242#27 = some (0x80001ff8, kLeaf 0x40000 .rw 1 0) ∧
    mode.kptPpn tree 0x7fd4242 0x40000 = 0x54242 ∧
    mode.kptPpn tree 0x7fd4282 0x40000 = 0x54282 ∧
    (mode.kptEntry tree 0x7fd4242 0x40000 (kLeaf 0x40000 .rw 1 0) 0x80001ff8).vpn =
      0x7ffffffc0000 := by decide +kernel

private def fill := 0x40403#27
private def hit := 0x40443#27
private def miss := 0x40603#27
private def addr := 0x80002010#64
private def entry := mode.kptEntry tree fill 0x80400 (kLeaf 0x80400 .rx 1 0) addr
private def cache : Tlb := vectorUpdate (vectorInit none) (tlbHash fill) (some entry)

theorem cache_ok : mode.kptTlbOk tree cache :=
  mode.kptTlbOk_write tree _ (mode.kptTlbOk_reset tree) fill addr 0x80400 .rx 0 0 1 0 rfl

/-- Same hash and masked VPN, different physical 4 KiB subpages. -/
theorem offset_hit :
    tlbHash hit = tlbHash fill ∧
    match_TLB_Entry entry 0 0 (BitVec.signExtend 47 hit) .S_Stage = true ∧
    entry.levelMask = 0x1ff ∧ entry.ppn = 0x80400 ∧
    mode.kptPpn tree fill 0x80400 = 0x80403 ∧
    mode.kptPpn tree hit 0x80400 = 0x80443 ∧
    tlb_get_ppn mode.width entry hit = 0x80443 := by decide +kernel

example : entry = mode.kptEntry tree hit 0x80400 (kLeaf 0x80400 .rx 1 0) addr :=
  mode.kptEntry_hit_eq tree fill hit 0x80400 _ addr offset_hit.2.1

/-- Reading the same hashed slot through the invariant preserves
the base page in the PTE while resolving the offset of the new VPN. -/
example : tlb_get_pte 8 entry = kLeaf 0x80400 .rx 1 0 ∧
    tlb_get_ppn mode.width entry hit = mode.kptPpn tree hit 0x80400 := by
  have hs : cache[tlbHash hit]'(tlbHash_lt hit) = some entry := by
    unfold cache
    rw [vectorUpdate, Vector.getElem_set! (tlbHash_lt hit), ite_eq_left offset_hit.1.symm]
  obtain ⟨_, ppn, perm, _, _, _, _, hw, _, _, _, hp⟩ :=
    mode.kptTlbOk_hit_fields tree cache cache_ok hit entry hs offset_hit.2.1
  have hwalk : tree.walk 2 hit = some (addr, kLeaf 0x80400 .rx 0 0) := rfl
  rw [show mode.rootLevel = 2 from rfl, hwalk, Option.some.injEq, Prod.mk.injEq] at hw
  have he := (kLeaf_inj hw.2).1
  rw [← he] at hp
  exact ⟨by decide +kernel, hp⟩

/-- Moving to the next 2 MiB region leaves the hash unchanged but
invalidates the tag match. -/
example : tlbHash miss = tlbHash fill ∧
    match_TLB_Entry entry 0 0 (BitVec.signExtend 47 miss) .S_Stage = false := by
  decide +kernel

/-- The 4 KiB leaf still uses the original entry representation. -/
example :
    tree.walk 2 0x40604#27 = some (0x80003020, kLeaf 0x80711 .rw 0 0) ∧
    mode.kptPpn tree 0x40604 0x80711 = 0x80711 ∧
    (mode.kptEntry tree 0x40604 0x80711 (kLeaf 0x80711 .rw 0 0) 0x80003020).levelMask = 0 := by
  decide +kernel

/-- Merely having a valid RX word is insufficient at an upper level. -/
example : ¬ (PTree.node 0x80002 (fun _ => kLeaf 0x80401 .rx 1 0) (fun _ => none)).wfKPages 1 := by
  intro hw
  have h : kLeaf 0x80401 .rx 1 0 = 0#64 ∨ validPage 1 (kLeaf 0x80401 .rx 1 0) :=
    hw.wfPages 2
  exact absurd h (by decide +kernel)

end Tests.SharedPages
