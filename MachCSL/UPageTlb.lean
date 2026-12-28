import MachCSL.UPageWalk
import MachCSL.PageMatch
import MachCSL.UTlb

/-! User TLB entries retain the walked level and base PPN. On a hit
the current VPN supplies the low PPN bits. The original VPN is used only
for the fill index and masked tag. -/
namespace MachCSL

variable [platform : Board] [TorRam]
open Sail LeanRV64D LeanRV64D.Functions

def userPageEntry {n : Nat} (lvl : Nat) (fill : BitVec n) (w cached addr : BitVec 64) : TLB_Entry :=
  { pageEntry lvl fill (pagePpn lvl (ptePpn w) fill) cached addr with global := uwkG w }

theorem userPage_pte {n : Nat} (lvl : Nat) (fill : BitVec n) (w cached addr : BitVec 64) :
    tlb_get_pte 8 (userPageEntry lvl fill w cached addr) = cached :=
  tlb_get_pte_pageEntry lvl fill (pagePpn lvl (ptePpn w) fill) cached addr

theorem PagingMode.userPage_ppn (m : PagingMode) (lvl : Nat) (hl : lvl ≤ m.rootLevel)
    (fill vpn : BitVec m.vpnBits) (w cached addr : BitVec 64) :
    tlb_get_ppn m.width (userPageEntry lvl fill w cached addr) vpn = pagePpn lvl (ptePpn w) vpn :=
  m.tlb_get_ppn_pageEntry lvl hl fill vpn (ptePpn w) cached addr

/-- A usable hit after a permission check. A prefetch uses the permissions
of its corresponding plain access but has a different A/D policy. -/
theorem PagingMode.userPage_hit_of (m : PagingMode) (D : UFoot) (orc : UOrc) (s : UWSt)
    (hp : UwkPins D s.file) (fill vpn : BitVec m.vpnBits) (lvl : Nat) (hl : lvl ≤ m.rootLevel)
    (acc check : MemoryAccessType mem_payload) (mxr sum : Bool)
    (w cached addr : BitVec 64) (hinv : uwkInv cached = false)
    (hcheck : runRW D orc s (check_PTE_permission acc .User .S_Stage mxr sum (uwkFl cached) (uwkExt cached) ()) =
      some (uwkPerm check mxr cached, s, orc))
    (hkeep : update_PTE_Bits cached acc .S_Stage = pure none) :
    runRW D orc s (Functions.translate_TLB_hit m.width 0#16 0#14 vpn acc .User mxr sum (tlbHash vpn)
      (userPageEntry lvl fill w cached addr) .S_Stage ()) =
        some (if uwkPermOk check mxr cached then .Ok (pagePpn lvl (ptePpn w) vpn, .PBMT_PMA, ())
          else .Err (.PTW_No_Permission (), ()), s, orc) := by
  have hpte : tlb_get_pte (if (m.width == 32 || m.width == 34) then 4 else 8)
      (userPageEntry lvl fill w cached addr) = cached := userPage_pte _ _ _ _ _
  unfold Functions.translate_TLB_hit
  cases hperm : uwkPermOk check mxr cached <;>
    simp only [runRW_bind, hpte, uwk_pte_is_invalid D orc s hp, Option.bind_some, hinv,
      Bool.false_eq_true, ite_false, hcheck, uwkPerm, hperm, ite_true]
  · rfl
  · erw [uwk_upd_none D orc s addr cached acc hkeep]
    simp only [Option.bind_some, m.userPage_ppn lvl hl]
    rfl

/-- The cached permission check may fault. A usable hit requires neither
a PTE write nor a TLB update. The outer translation dispatches a hit
requiring A/D bits to the ordinary miss path. -/
theorem PagingMode.userPage_hit (m : PagingMode) (D : UFoot) (orc : UOrc) (s : UWSt)
    (hp : UwkPins D s.file) (fill vpn : BitVec m.vpnBits) (lvl : Nat) (hl : lvl ≤ m.rootLevel)
    (acc : MemoryAccessType mem_payload) (hacc : utrAcc acc = true) (mxr sum : Bool)
    (w cached addr : BitVec 64) (hinv : uwkInv cached = false)
    (hkeep : update_PTE_Bits cached acc .S_Stage = pure none) :
    runRW D orc s (Functions.translate_TLB_hit m.width 0#16 0#14 vpn acc .User mxr sum (tlbHash vpn)
      (userPageEntry lvl fill w cached addr) .S_Stage ()) =
        some (if uwkPermOk acc mxr cached then .Ok (pagePpn lvl (ptePpn w) vpn, .PBMT_PMA, ())
          else .Err (.PTW_No_Permission (), ()), s, orc) :=
  m.userPage_hit_of D orc s hp fill vpn lvl hl acc acc mxr sum w cached addr hinv
    (uwk_check_perm D orc s hp cached acc hacc mxr sum (uwk_rw_of_valid cached hinv)) hkeep

set_option maxHeartbeats 2000000 in
/-- A successful walk can update A/D in the original leaf and fills
with the post-update PTE, without changing the page size. -/
theorem PagingMode.userPage_miss (m : PagingMode) (D : UFoot) (orc orc' : UOrc) (s s' : UWSt) (hdr : D.Dr .tlb = true) (hdw : D.Dw .tlb = true)
    (tlb : Tlb) (ht : s'.file .tlb = tlb) (vpn : BitVec m.vpnBits) (root : BitVec 44)
    (acc : MemoryAccessType mem_payload) (mxr sum : Bool) (lvl : Nat) (w addr : BitVec 64) (po : Option (BitVec 64))
    (hwalk : runRW D orc s (Functions.pt_walk m.width vpn acc .User mxr sum root m.rootLevel false .S_Stage ()) =
      some (.Ok (m.userPageOut lvl vpn w addr (uwkG w), ()), s, orc))
    (hupd : runRW D orc s (update_and_write_pte (.Physaddr addr) 8 w acc .S_Stage ()) =
      some (.Ok po, s', orc')) :
    runRW D orc s (Functions.translate_TLB_miss m.width 0#16 0#14 root vpn acc .User mxr sum .S_Stage ()) =
      some (.Ok (pagePpn lvl (ptePpn w) vpn, .PBMT_PMA, ()),
        UWSt.mk (s'.pin.set .tlb (vectorUpdate tlb (tlbHash vpn)
          (some (userPageEntry lvl vpn w (po.getD w) addr)))) s'.rs s'.mm s'.rv,
        orc') := by
  unfold Functions.translate_TLB_miss
  simp only [runRW_bind, m.get_root_level_eq, hwalk, userPageOut, pageOut, kptWalkOut, Option.bind_some]
  erw [hupd]
  have hh := m.tlbHash_eq vpn
  cases m <;> cases po <;> simp only [Option.getD_none, Option.getD_some, Option.bind_some] <;>
    uwk_run -bv [hh] <;>
    simp only [hh] <;> reduce_closed_widths <;>
    simp only [BitVec.setWidth_eq, userPageEntry, pageEntry, tlbEntryOf, PagingMode.vpnBits,
      PagingMode.width, Nat.reduceAdd, Nat.reduceSub] <;> rfl

/-- Every resident entry is justified by a valid aligned leaf. Its
cached A/D bits can differ from the current memory word. -/
def PagingMode.userPageTlbOk (m : PagingMode) (t : PTree) (tlb : Tlb) : Prop :=
  ∀ (i : Nat) (hi : i < 2 ^ 6) (ent : TLB_Entry), tlb[i] = some ent →
    ∃ (fill : BitVec m.vpnBits) (addr w cached : BitVec 64),
      tlbHash fill = i ∧ t.walk m.rootLevel fill = some (addr, w) ∧
      uwkInv w = false ∧ pte_is_non_leaf (uwkFl w) = false ∧
      pageAligned (t.leafLevel m.rootLevel fill) (ptePpn w) ∧
      pteAD w cached ∧
      ent = userPageEntry (t.leafLevel m.rootLevel fill) fill w cached addr

theorem PagingMode.userPageTlbOk_reset (m : PagingMode) (t : PTree) :
    m.userPageTlbOk t (vectorInit none) := by
  intro i hi ent h
  rw [vectorInit, Vector.getElem_replicate] at h
  contradiction

/-- The masked tag forces the same path, even for a different lookup VPN. -/
theorem PagingMode.userPageTlbOk_hit (m : PagingMode) (t : PTree) (tlb : Tlb)
    (h : m.userPageTlbOk t tlb) (vpn : BitVec m.vpnBits) (ent : TLB_Entry)
    (hslot : tlb[tlbHash vpn]'(tlbHash_lt vpn) = some ent)
    (hm : match_TLB_Entry ent 0#16 0#14 (BitVec.signExtend 47 vpn) .S_Stage = true) :
    ∃ (fill : BitVec m.vpnBits) (addr w cached : BitVec 64),
      t.walk m.rootLevel vpn = some (addr, w) ∧ uwkInv w = false ∧
      pte_is_non_leaf (uwkFl w) = false ∧
      pageAligned (t.leafLevel m.rootLevel vpn) (ptePpn w) ∧
      pteAD w cached ∧
      ent = userPageEntry (t.leafLevel m.rootLevel vpn) fill w cached addr := by
  obtain ⟨fill, addr, w, cached, _, hw, hv, hl, ha, had, rfl⟩ := h _ (tlbHash_lt vpn) ent hslot
  have hp := m.page_hit_path_global t fill vpn _ _ _ _ hm
  rw [PTree.walk_of_path_eq _ t _ _ hp] at hw
  unfold PTree.leafLevel at ha ⊢
  rw [hp] at ha ⊢
  exact ⟨fill, addr, w, cached, hw, hv, hl, ha, had, rfl⟩

private theorem userPage_flagsAD {w v : BitVec 64} (h : pteAD w v) :
    uwkG v = uwkG w ∧ pte_is_non_leaf (uwkFl v) = pte_is_non_leaf (uwkFl w) := by
  have hbits : ∀ (f : BitVec 8) (a d : BitVec 1),
      let g := _update_PTE_Flags_D (_update_PTE_Flags_A f a) d
      _get_PTE_Flags_G g = _get_PTE_Flags_G f ∧ pte_is_non_leaf g = pte_is_non_leaf f := by
    decide +kernel
  obtain ⟨a, d, rfl⟩ := h
  unfold uwkG uwkFl
  rw [flags_of_pteSetAD]
  have hbits' := hbits (Sail.BitVec.extractLsb w 7 0) a d
  exact ⟨congrArg (fun x => x == 1#1) hbits'.1, hbits'.2⟩

/-- A shared leaf can have multiple TLB entries in different slots.
An A/D write changes the single memory word while preserving all of them,
including aliases with a different fill VPN. -/
theorem PagingMode.userPageTlbOk_update (m : PagingMode) (t : PTree) (tlb : Tlb)
    (h : m.userPageTlbOk t tlb) (vpn : BitVec m.vpnBits)
    (addr w v : BitVec 64) (hw : t.walk m.rootLevel vpn = some (addr, w))
    (hv : pteAD w v) (hv0 : v ≠ 0#64) :
    m.userPageTlbOk (t.setLeaf m.rootLevel vpn v) tlb := by
  intro i hi ent hget
  obtain ⟨fill, aj, wj, cached, hh, hwj, hinv, hl, ha, had, hent⟩ := h i hi ent hget
  have hs : (t.setLeaf m.rootLevel vpn v).leafLevel m.rootLevel fill =
      t.leafLevel m.rootLevel fill := by
    simp only [PTree.leafLevel, PTree.path_setLeaf]
  by_cases hp : t.path m.rootLevel vpn = t.path m.rootLevel fill
  · rw [PTree.walk_of_path_eq m.rootLevel t vpn fill hp, hwj] at hw
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hw)
    obtain ⟨hg, hnl⟩ := userPage_flagsAD hv
    have hinv' : uwkInv v = false := by
      obtain ⟨a, d, rfl⟩ := hv
      rw [utlb_inv_setAD _ _ _ hl, hinv]
    refine ⟨fill, aj, v, cached, hh, PTree.walk_setLeaf_path_eq _ t _ _ v hv0 hp _ _ hwj,
      hinv', hnl.trans hl, ?_, pteAD_trans (pteAD_symm hv) had, ?_⟩
    · rw [hs, pteAD_ptePpn hv]
      exact ha
    · rw [hent, hs]
      unfold userPageEntry
      rw [pteAD_ptePpn hv, hg]
  · refine ⟨fill, aj, wj, cached, hh, ?_, hinv, hl, ?_, had, ?_⟩
    · rw [PTree.walk_setLeaf_other _ t _ _ v hp]; exact hwj
    · rw [hs]; exact ha
    · rw [hs]; exact hent

theorem PagingMode.userPageTlbOk_fill (m : PagingMode) (t : PTree) (tlb : Tlb)
    (h : m.userPageTlbOk t tlb) (vpn : BitVec m.vpnBits)
    (addr w v : BitVec 64) (hw : t.walk m.rootLevel vpn = some (addr, w))
    (hinv : uwkInv w = false) (hl : pte_is_non_leaf (uwkFl w) = false)
    (ha : pageAligned (t.leafLevel m.rootLevel vpn) (ptePpn w))
    (hv : pteAD w v) :
    m.userPageTlbOk t (vectorUpdate tlb (tlbHash vpn)
      (some (userPageEntry (t.leafLevel m.rootLevel vpn) vpn w v addr))) := by
  intro i hi ent hget
  rw [vectorUpdate, Vector.getElem_set! hi] at hget
  split at hget
  · rename_i heq
    exact ⟨vpn, addr, w, v, heq, hw, hinv, hl, ha, hv, (Option.some.inj hget).symm⟩
  · exact h i hi ent hget

end MachCSL
