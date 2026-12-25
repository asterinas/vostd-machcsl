import MachCSL.Reference
import MachCSL.UPagePrefetch
import MachCSL.UPageTranslate

/-! Check the user translation results independently of the supervisor
accessors. The Sail execution tests in ArchSem also run real user cycles. -/

namespace Tests.UserPages
open MachCSL LeanRV64D LeanRV64D.Functions Sail

private def m := PagingMode.sv57
private def slot := pteAddr 0x80006 0
private def vpn : BitVec m.vpnBits := 0x80403
private def other : BitVec m.vpnBits := 0x80443
private def word := mkPte 0 0x77
private def tree : PTree := .node 0x80006 (fun i => if i = 0#9 then word else 0) (fun _ => none)
private def entry := userPageEntry 4 vpn word word slot
private def cache : Tlb := vectorUpdate (vectorInit none) (tlbHash vpn) (some entry)

example : tree.wfUserPages m.rootLevel := by
  intro i
  by_cases h : i = 0#9
  · subst i; exact Or.inr (by decide +kernel)
  · exact Or.inl (ite_eq_right h)

theorem filled : m.userPageTlbOk tree cache :=
  m.userPageTlbOk_fill tree _ (m.userPageTlbOk_reset tree) vpn slot word word
    rfl rfl rfl rfl (pteAD_refl _)

/-- The leaf is global, so the tag still matches at another ASID.
The return PPN uses the low 36 bits of the current VPN. -/
example : tlbHash vpn = tlbHash other ∧
    match_TLB_Entry entry 17 0 (BitVec.signExtend 47 other) .S_Stage = true ∧
    tlb_get_ppn m.width entry other = 0x80443 ∧
    entry.levelMask = 0xfffffffff := by decide +kernel

/-- A store through a third VPN updates the shared word without
invalidating the previous A/D snapshot in the cache. -/
example : m.userPageTlbOk (tree.setLeaf m.rootLevel 0x80404#45 (mkPte 0 0xf7)) cache :=
  m.userPageTlbOk_update tree cache filled 0x80404#45 slot word _ rfl
    ⟨1, 1, rfl⟩ (by decide +kernel)

/-- Invalid PTEs take priority over bad alignment. A valid misaligned
leaf faults before the U permission check. -/
example : m.userPageRes vpn (.Load .Data) false 1 (some (slot, mkPte 1 0x02)) =
    .Err (.PTW_Invalid_PTE (), ()) := rfl

example : m.userPageRes vpn (.Load .Data) false 1 (some (slot, mkPte 1 0x03)) =
    .Err (.PTW_Misaligned (), ()) := rfl

example : m.userPageRes vpn (.Load .Data) false 1 (some (slot, mkPte 0 0x03)) =
    .Err (.PTW_No_Permission (), ()) := rfl

end Tests.UserPages
