import MachCSL.UPageTlb
import MachCSL.UTranslateWalk

/-! End-to-end user translations for a mixed-size tree. Both the ordinary
miss and the implicit re-walk for hardware A/D updates read the owned
memory. A usable TLB hit agrees with the walk and leaves memory alone. -/

namespace MachCSL

variable [platform : Board] [TorRam]
open Sail LeanRV64D LeanRV64D.Functions

private theorem page_update (w : BitVec 64) (acc : MemoryAccessType mem_payload) (ha : utrAcc acc = true) :
    ∃ po : Option (BitVec 64), update_PTE_Bits w acc .S_Stage = pure po ∧ pteAD w (po.getD w) := by
  have hpl : accPlain acc := by
    cases acc <;> first | rfl | contradiction
  obtain ⟨a, d, he⟩ := pteAD_refl w
  have hu := update_PTE_Bits_pteSetAD w a d acc hpl
  rw [← he] at hu
  split at hu
  · exact ⟨_, hu, 1#1, _, rfl⟩
  · exact ⟨_, hu, pteAD_refl w⟩

private def walkAnswer {m : PagingMode} :
    Result (PTW_Output m.width × Unit) (PTW_Error × Unit) →
      Result (BitVec 44 × page_based_mem_type × Unit) (PTW_Error × Unit)
  | .Ok (out, u) => .Ok (out.ppn, out.pbmt, u)
  | .Err e => .Err e

/-- Usable hits are read-only. Every other lookup runs the miss helper,
including an otherwise matching entry whose A/D bits need updating. -/
private theorem PagingMode.userPage_dispatch (m : PagingMode) (D : UFoot) (orc : UOrc)
    (s : UWSt) (hw : UwkPins D s.file) (hdr : D.Dr .tlb = true)
    (hcp : D.Dr .cur_privilege = true) (tlb : Tlb) (ht : s.file .tlb = tlb)
    (t : PTree) (hok : m.userPageTlbOk t tlb) (vpn : BitVec m.vpnBits)
    (acc : MemoryAccessType mem_payload) (ha : utrAcc acc = true) (mxr sum : Bool) :
    runRW D orc s (Functions.translate m.width 0#16 0#14 t.base vpn acc .User mxr sum .S_Stage ()) =
      runRW D orc s (Functions.translate_TLB_miss m.width 0#16 0#14 t.base vpn acc .User mxr sum .S_Stage ()) ∨
    runRW D orc s (Functions.translate m.width 0#16 0#14 t.base vpn acc .User mxr sum .S_Stage ()) =
      some (walkAnswer (m := m) (m.userPageRes vpn acc mxr
        (t.leafLevel m.rootLevel vpn) (t.walk m.rootLevel vpn)), s, orc) := by
  cases hg : tlb[tlbHash vpn]! with
  | none =>
    exact Or.inl (m.utlb_translate_of_miss D orc s t.base vpn acc .User mxr sum _
      (m.utlb_lookup_empty D orc s hdr tlb ht vpn hg) hcp rfl)
  | some ent =>
    cases hm : match_TLB_Entry ent 0#16 0#14 (BitVec.signExtend 47 vpn) .S_Stage with
    | false =>
      exact Or.inl (m.utlb_translate_of_miss D orc s t.base vpn acc .User mxr sum _
        (m.utlb_lookup_other D orc s hdr tlb ht vpn ent hg hm) hcp rfl)
    | true =>
      have hlookup := m.utlb_lookup_hit D orc s hdr tlb ht vpn ent hg hm
      obtain ⟨po, hu, _⟩ := page_update (tlb_get_pte 8 ent) acc ha
      cases po with
      | some v =>
        exact Or.inl (m.utlb_translate_rewalk D orc s hw t.base vpn acc .User mxr sum _ ent v hlookup hcp hu)
      | none =>
        right
        apply m.utlb_translate_of_hit D orc s t.base vpn acc .User mxr sum _ ent _ hlookup hu
        rw [getElem!_pos tlb (tlbHash vpn) (tlbHash_lt vpn)] at hg
        obtain ⟨fill, addr, w, cached, hleaf, hinv, hnl, hal, had, rfl⟩ :=
          m.userPageTlbOk_hit t tlb hok vpn ent hg hm
        rw [userPage_pte] at hu
        obtain ⟨a, d, rfl⟩ := had
        rw [m.userPage_hit D orc s hw fill vpn (t.leafLevel m.rootLevel vpn) (t.pageLevel_le _ vpn) acc ha mxr sum
          w _ addr ((utlb_inv_setAD w a d hnl).trans hinv) hu]
        simp only [hleaf, userPageRes, hinv, Bool.false_eq_true, ite_false, hal, not_true,
          utlb_permOk_setAD]
        cases uwkPermOk acc mxr w <;> rfl

/-- Under an arbitrary coherent TLB, a missing, invalid, misaligned or
denying entry faults without changing the TLB, memory or reservation. -/
theorem PagingMode.utr_translate_pages_err (m : PagingMode)
    (D : UFoot) (orc : UOrc) (s : UWSt) (hp : UtrPins D s m) (hw : UwkPins D s.file)
    (hdr : D.Dr .tlb = true) (tlb : Tlb) (ht : s.file .tlb = tlb)
    (t : PTree) (hr : utrRoot (s.file .satp) = t.base) (hok : m.userPageTlbOk t tlb)
    (hwf : t.wfUserPages m.rootLevel) (hm : uwkTreeMem s.mm t m.rootLevel)
    (va : BitVec 64)
    (acc : MemoryAccessType mem_payload) (ha : utrAcc acc = true)
    (hN : ∀ addr w, t.walk m.rootLevel (m.vpnOf va) = some (addr, w) → _get_PTE_Ext_N (uwkExt w) = 0#1)
    (e : PTW_Error) (herr : m.userPageRes (m.vpnOf va) acc (utrMxr (s.file .mstatus))
      (t.leafLevel m.rootLevel (m.vpnOf va))
      (t.walk m.rootLevel (m.vpnOf va)) = .Err (e, ())) :
    runRW D orc s (utrTranslate s va acc m) = some (.Err (e, ()), s, orc) := by
  unfold utrTranslate
  rw [hr]
  rcases m.userPage_dispatch D orc s hw hdr hp.dcp tlb ht t hok (m.vpnOf va) acc ha
      (utrMxr (s.file .mstatus)) (utrSum (s.file .mstatus)) with hmiss | hhit
  · have hwalk := m.uwk_pt_walk_pages D orc s hw t hwf hm _ acc ha
      (utrMxr (s.file .mstatus)) (utrSum (s.file .mstatus)) hN
    rw [herr] at hwalk
    rw [hmiss]
    exact m.utlb_miss_err D orc s _ _ acc _ _ e hwalk
  · rw [herr] at hhit
    exact hhit

/-- Lift a failed mixed-size translation to its full user trap record. -/
theorem PagingMode.utr_translateAddr_pages_err (m : PagingMode)
    (D : UFoot) (orc : UOrc) (s : UWSt) (hp : UtrPins D s m) (hw : UwkPins D s.file)
    (hdr : D.Dr .tlb = true) (tlb : Tlb) (ht : s.file .tlb = tlb)
    (t : PTree) (hr : utrRoot (s.file .satp) = t.base) (hok : m.userPageTlbOk t tlb)
    (hwf : t.wfUserPages m.rootLevel) (hm : uwkTreeMem s.mm t m.rootLevel)
    (va : BitVec 64) (hc : m.canonical va)
    (acc : MemoryAccessType mem_payload) (ha : utrAcc acc = true)
    (hN : ∀ addr w, t.walk m.rootLevel (m.vpnOf va) = some (addr, w) → _get_PTE_Ext_N (uwkExt w) = 0#1)
    (e : PTW_Error) (herr : m.userPageRes (m.vpnOf va) acc (utrMxr (s.file .mstatus))
      (t.leafLevel m.rootLevel (m.vpnOf va))
      (t.walk m.rootLevel (m.vpnOf va)) = .Err (e, ())) :
    runRW D orc s (translateAddr (.Virtaddr va) acc .User) = some (.Err (utrException acc va e, ()), s, orc) := by
  exact utr_translateAddr_err D orc orc s s hp va acc ha hc e
    (m.utr_translate_pages_err D orc s hp hw hdr tlb ht t hr hok hwf hm va acc ha hN e herr)

/-- A usable cached translation leaves the whole state alone. Otherwise
Sail determines whether a memory word changes. The filled TLB agrees
with the tree after this update, even for other VPNs in the leaf. -/
def PagingMode.userPagePost (m : PagingMode) (t : PTree) (tlb : Tlb) (vpn : BitVec m.vpnBits)
    (addr w : BitVec 64) (acc : MemoryAccessType mem_payload) (s next : UWSt) : Prop :=
  next = s ∨ ∃ po : Option (BitVec 64),
    update_PTE_Bits w acc .S_Stage = pure po ∧ pteAD w (po.getD w) ∧
    let lvl := t.leafLevel m.rootLevel vpn
    let filled := vectorUpdate tlb (tlbHash vpn) (some (userPageEntry lvl vpn w (po.getD w) addr))
    next = { utrAfterAD s addr po with pin := s.pin.set .tlb filled } ∧
    m.userPageTlbOk (match po with
      | none => t
      | some v => t.setLeaf m.rootLevel vpn v) filled

/-- A granting, aligned mapping of any legal size, with no cold-cache
assumption. The result PPN combines the aligned page base with the
skipped VPN indices. -/
theorem PagingMode.utr_translate_pages_ok (m : PagingMode)
    (D : UFoot) (orc : UOrc) (s : UWSt) (hp : UtrPins D s m) (hw : UwkPins D s.file)
    (hdr : D.Dr .tlb = true) (hdw : D.Dw .tlb = true) (tlb : Tlb) (ht : s.file .tlb = tlb)
    (t : PTree) (hr : utrRoot (s.file .satp) = t.base) (hok : m.userPageTlbOk t tlb)
    (hwf : t.wfUserPages m.rootLevel) (hm : uwkTreeMem s.mm t m.rootLevel)
    (va : BitVec 64)
    (acc : MemoryAccessType mem_payload) (ha : utrAcc acc = true)
    (addr w : BitVec 64) (hleaf : t.walk m.rootLevel (m.vpnOf va) = some (addr, w))
    (hinv : uwkInv w = false) (hN : _get_PTE_Ext_N (uwkExt w) = 0#1)
    (hal : pageAligned (t.leafLevel m.rootLevel (m.vpnOf va)) (ptePpn w))
    (hperm : uwkPermOk acc (utrMxr (s.file .mstatus)) w = true) :
    let lvl := t.leafLevel m.rootLevel (m.vpnOf va)
    ∃ next, m.userPagePost t tlb (m.vpnOf va) addr w acc s next ∧
      runRW D orc s (utrTranslate s va acc m) =
        some (.Ok (pagePpn lvl (ptePpn w) (m.vpnOf va), .PBMT_PMA, ()), next, orc) := by
  intro lvl
  have hrsp : m.userPageRes (m.vpnOf va) acc (utrMxr (s.file .mstatus)) lvl
      (t.walk m.rootLevel (m.vpnOf va)) =
      .Ok (m.userPageOut lvl (m.vpnOf va) w addr (uwkG w), ()) := by
    simp only [lvl, hleaf, userPageRes, hinv, Bool.false_eq_true, ite_false, hal,
      not_true, hperm, ite_true]
  rcases m.userPage_dispatch D orc s hw hdr hp.dcp tlb ht t hok (m.vpnOf va) acc ha
      (utrMxr (s.file .mstatus)) (utrSum (s.file .mstatus)) with hmiss | hhit
  · have hwalk := m.uwk_pt_walk_pages D orc s hw t hwf hm (m.vpnOf va) acc ha
      (utrMxr (s.file .mstatus)) (utrSum (s.file .mstatus)) (by
        intro a v h
        rw [hleaf] at h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        exact hN)
    rw [hrsp] at hwalk
    obtain ⟨po, hu, had⟩ := page_update w acc ha
    have hwrite : runRW D orc s (update_and_write_pte (.Physaddr addr) 8 w acc .S_Stage ()) =
        some (.Ok po, utrAfterAD s addr po, orc) := by
      cases po with
      | none => exact uwk_upd_none D orc s addr w acc hu
      | some v =>
        obtain ⟨haddr, hread⟩ := hm _ _ (PTree.walk_mem_entries _ t _ _ _ hleaf)
        exact uwk_upd_write D orc s hw addr haddr w v hread acc hu
    let filled := vectorUpdate tlb (tlbHash (m.vpnOf va))
      (some (userPageEntry lvl (m.vpnOf va) w (po.getD w) addr))
    refine ⟨{ utrAfterAD s addr po with pin := s.pin.set .tlb filled }, ?_, ?_⟩
    · refine Or.inr ⟨po, hu, had, rfl, ?_⟩
      have hl := t.wfUserPages_leaf hwf _ hleaf
      have hf := m.userPageTlbOk_fill t tlb hok _ addr w _ hleaf hinv hl hal had
      cases po with
      | none => exact hf
      | some v =>
        apply m.userPageTlbOk_update t _ hf _ addr w v hleaf had
        change pteAD w v at had
        obtain ⟨a, d, he⟩ := had
        have hv : uwkInv v = false := by rw [he, utlb_inv_setAD w a d hl, hinv]
        intro hzero
        rw [hzero, uwk_inv_zero] at hv
        contradiction
    · unfold utrTranslate
      rw [hr, hmiss]
      have ht' : (utrAfterAD s addr po).file .tlb = tlb := by cases po <;> exact ht
      have hres := m.userPage_miss D orc orc s _ hdr hdw tlb ht' _ t.base acc _ _ lvl w addr po hwalk hwrite
      cases po <;> exact hres
  · refine ⟨s, Or.inl rfl, ?_⟩
    unfold utrTranslate
    rw [hr]
    rw [hrsp] at hhit
    exact hhit

/-- Lift a successful translation to a full physical address, keeping
the original byte offset and the A/D and TLB effects. -/
theorem PagingMode.utr_translateAddr_pages_ok (m : PagingMode)
    (D : UFoot) (orc : UOrc) (s : UWSt) (hp : UtrPins D s m) (hw : UwkPins D s.file)
    (hdr : D.Dr .tlb = true) (hdw : D.Dw .tlb = true) (tlb : Tlb) (ht : s.file .tlb = tlb)
    (t : PTree) (hr : utrRoot (s.file .satp) = t.base) (hok : m.userPageTlbOk t tlb)
    (hwf : t.wfUserPages m.rootLevel) (hm : uwkTreeMem s.mm t m.rootLevel)
    (va : BitVec 64) (hc : m.canonical va)
    (acc : MemoryAccessType mem_payload) (ha : utrAcc acc = true)
    (addr w : BitVec 64) (hleaf : t.walk m.rootLevel (m.vpnOf va) = some (addr, w))
    (hinv : uwkInv w = false) (hN : _get_PTE_Ext_N (uwkExt w) = 0#1)
    (hal : pageAligned (t.leafLevel m.rootLevel (m.vpnOf va)) (ptePpn w))
    (hperm : uwkPermOk acc (utrMxr (s.file .mstatus)) w = true) :
    let lvl := t.leafLevel m.rootLevel (m.vpnOf va)
    ∃ next, m.userPagePost t tlb (m.vpnOf va) addr w acc s next ∧
      runRW D orc s (translateAddr (.Virtaddr va) acc .User) =
        some (.Ok (.Physaddr (paOf (pagePpn lvl (ptePpn w) (m.vpnOf va)) va), .PBMT_PMA, ()), next, orc) := by
  intro lvl
  obtain ⟨next, hpost, htr⟩ := m.utr_translate_pages_ok D orc s hp hw hdr hdw tlb ht t hr hok hwf hm
    va acc ha addr w hleaf hinv hN hal hperm
  exact ⟨next, hpost, utr_translateAddr_ok D orc orc s next hp va acc ha hc _ .PBMT_PMA htr⟩

end MachCSL
