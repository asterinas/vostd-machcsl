/-
User-mode translation on a TLB miss, from the owned byte map to Sail's
translateAddr. The hypotheses describe the tree and register file. The
execution of the walk, the A/D update and the TLB fill are conclusions.
-/
import MachCSL.UTlb

namespace MachCSL

variable [platform : Board] [TorRam]

open Sail LeanRV64D LeanRV64D.Functions

/-- An empty slot or a collision with an unrelated page. -/
def PagingMode.utrCold (m : PagingMode) (tlb : Tlb) (va : BitVec 64) : Prop :=
  ∀ ent, tlb[tlbHash (m.vpnOf va)]! = some ent →
    match_TLB_Entry ent 0#16 0#14 (BitVec.signExtend 47 (m.vpnOf va)) .S_Stage = false

theorem PagingMode.utrCold_of_empty (m : PagingMode) (tlb : Tlb) (va : BitVec 64)
    (h : tlb[tlbHash (m.vpnOf va)]! = none) : m.utrCold tlb va := by
  intro ent he
  rw [h] at he
  contradiction

private theorem lookup_cold {m : PagingMode} (D : UFoot) (orc : UOrc) (s : UWSt) (hdr : D.Dr .tlb = true)
    (tlb : Tlb) (ht : s.file .tlb = tlb) (va : BitVec 64) (hcold : m.utrCold tlb va) :
    runRW D orc s (lookup_TLB m.width 0#16 0#14 (m.vpnOf va) .S_Stage) = some (none, s, orc) := by
  cases h : tlb[tlbHash (m.vpnOf va)]! with
  | none => exact m.utlb_lookup_empty D orc s hdr tlb ht _ h
  | some ent => exact m.utlb_lookup_other D orc s hdr tlb ht _ ent h (hcold _ h)

/-- A missing or invalid entry, or a permission fault. No TLB or memory
write happens before the walk has validated the leaf and its permissions. -/
theorem PagingMode.utr_translateAddr_cold_err (m : PagingMode)
    (D : UFoot) (orc : UOrc) (s : UWSt) (hp : UtrPins D s m) (hw : UwkPins D s.file)
    (hdr : D.Dr .tlb = true) (tlb : Tlb) (ht : s.file .tlb = tlb)
    (t : PTree) (hr : utrRoot (s.file .satp) = t.base)
    (hwf : t.wfU m.rootLevel) (hm : uwkTreeMem s.mm t m.rootLevel)
    (va : BitVec 64) (hc : m.canonical va) (hcold : m.utrCold tlb va)
    (acc : MemoryAccessType mem_payload) (ha : utrAcc acc = true)
    (hN : ∀ addr w, t.walk m.rootLevel (m.vpnOf va) = some (addr, w) → _get_PTE_Ext_N (uwkExt w) = 0#1)
    (e : PTW_Error) (herr : m.uwkWalkRes acc (utrMxr (s.file .mstatus))
      (t.walk m.rootLevel (m.vpnOf va)) = .Err (e, ())) :
    runRW D orc s (translateAddr (.Virtaddr va) acc .User) = some (.Err (utrException acc va e, ()), s, orc) := by
  have hwalk := m.uwk_pt_walk D orc s hw t hwf hm _ acc ha
    (utrMxr (s.file .mstatus)) (utrSum (s.file .mstatus)) hN
  rw [herr] at hwalk
  apply utr_translateAddr_err D orc orc s s hp va acc ha hc e
  unfold utrTranslate
  rw [hr]
  exact m.utlb_translate_of_miss D orc s _ _ acc .User _ _ _ (lookup_cold D orc s hdr tlb ht va hcold)
    hp.dcp (m.utlb_miss_err D orc s _ _ acc _ _ e hwalk)

/-- The byte-map and reservation effects of a successful implicit update. -/
def utrAfterAD (s : UWSt) (addr : BitVec 64) : Option (BitVec 64) → UWSt
  | none => s
  | some v => { s with mm := bmWrite s.mm addr 8 v, rv := false }

private theorem user_update (w : BitVec 64) (acc : MemoryAccessType mem_payload) (ha : utrAcc acc = true) :
    ∃ po : Option (BitVec 64), update_PTE_Bits w acc .S_Stage = pure po ∧ pteAD w (po.getD w) := by
  have hpl : accPlain acc := by
    cases acc <;> first | rfl | contradiction
  obtain ⟨a, d, he⟩ := pteAD_refl w
  have hu := update_PTE_Bits_pteSetAD w a d acc hpl
  rw [← he] at hu
  split at hu
  · exact ⟨_, hu, 1#1, _, rfl⟩
  · exact ⟨_, hu, pteAD_refl w⟩

/-- A granting, non-global 4 KiB mapping. The physical address uses the
full virtual page number for the selected mode and the original offset.
Sail determines whether the PTE changes. The TLB always receives the
post-update word, and only a write invalidates the local reservation. -/
theorem PagingMode.utr_translateAddr_cold_ok (m : PagingMode)
    (D : UFoot) (orc : UOrc) (s : UWSt) (hp : UtrPins D s m) (hw : UwkPins D s.file)
    (hdr : D.Dr .tlb = true) (hdw : D.Dw .tlb = true) (tlb : Tlb) (ht : s.file .tlb = tlb)
    (t : PTree) (hr : utrRoot (s.file .satp) = t.base)
    (hwf : t.wfU m.rootLevel) (hm : uwkTreeMem s.mm t m.rootLevel)
    (va : BitVec 64) (hc : m.canonical va) (hcold : m.utrCold tlb va)
    (acc : MemoryAccessType mem_payload) (ha : utrAcc acc = true)
    (addr w : BitVec 64) (hleaf : t.walk m.rootLevel (m.vpnOf va) = some (addr, w))
    (hinv : uwkInv w = false) (hN : _get_PTE_Ext_N (uwkExt w) = 0#1) (hG : uwkG w = false)
    (hperm : uwkPermOk acc (utrMxr (s.file .mstatus)) w = true) :
    ∃ po : Option (BitVec 64), update_PTE_Bits w acc .S_Stage = pure po ∧ pteAD w (po.getD w) ∧
      runRW D orc s (translateAddr (.Virtaddr va) acc .User) =
        some (.Ok (.Physaddr (paOf (ptePpn w) va), .PBMT_PMA, ()),
          { utrAfterAD s addr po with pin := s.pin.set .tlb (vectorUpdate tlb (tlbHash (m.vpnOf va))
              (some (tlbEntryOf 0#16 (m.vpnOf va) (ptePpn w) (po.getD w) addr))) }, orc) := by
  have hwalk := m.uwk_pt_walk D orc s hw t hwf hm (m.vpnOf va) acc ha
    (utrMxr (s.file .mstatus)) (utrSum (s.file .mstatus)) (by
      intro a v h
      rw [hleaf] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact hN)
  simp only [hleaf, PagingMode.uwkWalkRes, hinv, Bool.false_eq_true, ite_false, hperm, ite_true, hG] at hwalk
  obtain ⟨po, hu, had⟩ := user_update w acc ha
  have hwrite : runRW D orc s (update_and_write_pte (.Physaddr addr) 8 w acc .S_Stage ()) =
      some (.Ok po, utrAfterAD s addr po, orc) := by
    cases po with
    | none => exact uwk_upd_none D orc s addr w acc hu
    | some v =>
      obtain ⟨hok, hread⟩ := hm _ _ (PTree.walk_mem_entries _ t _ _ _ hleaf)
      exact uwk_upd_write D orc s hw addr hok w v hread acc hu
  refine ⟨po, hu, had, ?_⟩
  apply utr_translateAddr_ok D orc orc s _ hp va acc ha hc (ptePpn w) .PBMT_PMA
  unfold utrTranslate
  rw [hr]
  apply m.utlb_translate_of_miss D orc s _ _ acc .User _ _ _ (lookup_cold D orc s hdr tlb ht va hcold) hp.dcp
  have ht' : (utrAfterAD s addr po).file .tlb = tlb := by cases po <;> exact ht
  have hmiss := m.utlb_miss_ok D orc orc s _ hdr hdw tlb ht' _ t.base acc _ _ w addr po hwalk hwrite
  cases po <;> exact hmiss

end MachCSL
