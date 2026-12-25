import MachCSL.UWalk
import MachCSL.Superpage

/-! User S-stage walks for ordinary leaves, including superpages.
Keep misalignment distinct from invalid entries and permission faults. -/
namespace MachCSL

variable [platform : Board] [TorRam]
open Sail LeanRV64D LeanRV64D.Functions

def PagingMode.userPageOut (m : PagingMode) (lvl : Nat) (vpn : BitVec m.vpnBits)
    (w addr : BitVec 64) (g : Bool) : PTW_Output m.width :=
  { m.pageOut lvl vpn (ptePpn w) w addr with global := g }

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem PagingMode.uwk_walk_super_of (m : PagingMode) (D : UFoot) (orc : UOrc) (s : UWSt) (hp : UwkPins D s.file) (vpn : BitVec m.vpnBits)
    (acc check : MemoryAccessType mem_payload) (mxr sum : Bool) (base : BitVec 44) (lvl : Nat) (hl : 0 < lvl ∧ lvl ≤ m.rootLevel)
    (g : Bool) (w : BitVec 64)
    (hok : pteAddrOk (pteAddr base (vpnIdx vpn lvl))) (hr : bmRead s.mm (pteAddr base (vpnIdx vpn lvl)) 8 = some w)
    (hinv : uwkInv w = false) (hnl : pte_is_non_leaf (uwkFl w) = false) (hN : _get_PTE_Ext_N (uwkExt w) = 0#1)
    (hperm : runRW D orc s (check_PTE_permission acc .User .S_Stage mxr sum (uwkFl w) (uwkExt w) ()) =
      some (uwkPerm check mxr w, s, orc)) :
    runRW D orc s (Functions.pt_walk m.width vpn acc .User mxr sum base lvl g .S_Stage ()) =
      some (if ¬pageAligned lvl (ptePpn w) then .Err (.PTW_Misaligned (), ())
        else if uwkPermOk check mxr w then
          .Ok (m.userPageOut lvl vpn w (pteAddr base (vpnIdx vpn lvl)) (g || uwkG w), ())
        else .Err (.PTW_No_Permission (), ()), s, orc) := by
  uwk_pins hp
  have mis : (BitVec.extractLsb' 0 (9 * lvl) (PPN_of_PTE w) != 0#(9 * lvl)) =
      decide (¬pageAligned lvl (ptePpn w)) := by
    change (BitVec.extractLsb' 0 (9 * lvl) (ptePpn w) != 0#(9 * lvl)) = _
    apply Bool.eq_iff_iff.mpr
    rw [bne_iff_ne, decide_eq_true_eq]
    rfl
  cases m <;> simp only [PagingMode.rootLevel] at hl
  all_goals obtain rfl | rfl | rfl | rfl : lvl = 1 ∨ lvl = 2 ∨ lvl = 3 ∨ lvl = 4 := by omega
  all_goals try (exfalso; omega)
  all_goals
    uwk_level_valid
    erw [mis]
    simp only [decide_eq_true_eq]
    split
    · rfl
    · sail_norm
      simp only [runRW_bind]
      erw [hperm]
      cases hok' : uwkPermOk check mxr w <;> simp only [Option.bind_some, uwkPerm, hok', ↓reduceIte] <;> sail_norm
      all_goals try rfl
      all_goals
        simp only [runRW_bind, Option.bind_some, utr_readReg D orc s _ hDmenv, hmenv]
        sail_norm
        rfl

/-- The tree records where to stop. Alignment, U/R/W/X, and the reserved
bits are checked by the walk so that a malformed leaf can produce a fault. -/
def PTree.wfUserPages : Nat → PTree → Prop
  | 0, t => t.wfU 0
  | j+1, t => ∀ i, match t.kids i with
    | some c => t.ents i = kPtr c.base ∧ c.wfUserPages j
    | none => t.ents i = 0#64 ∨
        ((t.ents i).getLsbD 0 = true ∧ t.ents i &&& 0xE#64 ≠ 0#64)

theorem PTree.wfUserPages_of_wfU (lvl : Nat) (t : PTree) (hw : t.wfU lvl) :
    t.wfUserPages lvl := by
  induction lvl generalizing t with
  | zero => exact hw
  | succ i ih =>
    intro j
    have h := hw j
    cases hk : t.kids j with
    | none => rw [hk] at h; exact Or.inl h
    | some c =>
      rw [hk] at h
      exact ⟨h.1, ih c h.2⟩

/-- Successful slot selection in a user table never produces a pointer. -/
theorem PTree.wfUserPages_leaf {lvl n : Nat} (t : PTree) (hw : t.wfUserPages lvl)
    (vpn : BitVec n) {addr w : BitVec 64} (h : t.walk lvl vpn = some (addr, w)) :
    pte_is_non_leaf (uwkFl w) = false := by
  induction lvl generalizing t with
  | zero =>
    have he := (hw (vpnIdx vpn 0)).2
    simp only [PTree.walk] at h
    split at h
    · contradiction
    · rename_i hn
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact uwk_leaf_of_rwx _ (he.resolve_left hn).2
  | succ j ih =>
    have he := hw (vpnIdx vpn (j+1))
    simp only [PTree.walk] at h
    cases hk : t.kids (vpnIdx vpn (j+1)) with
    | some c =>
      rw [hk] at he h
      exact ih c he.2 h
    | none =>
      rw [hk] at he h
      simp only at he h
      split at h
      · contradiction
      · rename_i hn
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        exact uwk_leaf_of_rwx _ (he.resolve_left hn).2

/-- The hardware checks alignment after PTE validity and before permissions. -/
def PagingMode.userPageRes (m : PagingMode) (vpn : BitVec m.vpnBits)
    (acc : MemoryAccessType mem_payload) (mxr : Bool) (lvl : Nat) :
    Option (BitVec 64 × BitVec 64) → Result (PTW_Output m.width × Unit) (PTW_Error × Unit)
  | none => .Err (.PTW_Invalid_PTE (), ())
  | some (addr, w) =>
    if uwkInv w then .Err (.PTW_Invalid_PTE (), ())
    else if ¬pageAligned lvl (ptePpn w) then .Err (.PTW_Misaligned (), ())
    else if uwkPermOk acc mxr w then .Ok (m.userPageOut lvl vpn w addr (uwkG w), ())
    else .Err (.PTW_No_Permission (), ())

private theorem PagingMode.userPageSlot (m : PagingMode) (D : UFoot) (orc : UOrc) (s : UWSt)
    (hp : UwkPins D s.file) (lvl : Nat) (hl : lvl ≤ m.rootLevel)
    (base : BitVec 44) (vpn : BitVec m.vpnBits) (w : BitVec 64)
    (ok : pteAddrOk (pteAddr base (vpnIdx vpn lvl)))
    (rd : bmRead s.mm (pteAddr base (vpnIdx vpn lvl)) 8 = some w)
    (hw : w = 0#64 ∨ (w.getLsbD 0 = true ∧ w &&& 0xE#64 ≠ 0#64))
    (acc check : MemoryAccessType mem_payload) (mxr sum : Bool)
    (hperm : ∀ v, (uwkR v || !uwkW v) = true →
      runRW D orc s (check_PTE_permission acc .User .S_Stage mxr sum (uwkFl v) (uwkExt v) ()) =
        some (uwkPerm check mxr v, s, orc))
    (hN : w ≠ 0#64 → _get_PTE_Ext_N (uwkExt w) = 0#1) :
    runRW D orc s (Functions.pt_walk m.width vpn acc .User mxr sum base lvl false .S_Stage ()) =
      some (m.userPageRes vpn check mxr lvl
        (if w = 0#64 then none else some (pteAddr base (vpnIdx vpn lvl), w)), s, orc) := by
  rcases hw with rfl | ⟨hv, hrwx⟩
  · exact m.uwk_walk_inv D orc s hp vpn acc mxr sum base lvl hl false _ ok rd uwk_inv_zero
  have hne : w ≠ 0#64 := by intro h; rw [h] at hv; exact absurd hv (by decide)
  rw [ite_eq_right hne, PagingMode.userPageRes]
  cases hinv : uwkInv w with
  | true => exact m.uwk_walk_inv D orc s hp vpn acc mxr sum base lvl hl false _ ok rd hinv
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    have hperm' := hperm w (uwk_rw_of_valid w hinv)
    cases lvl with
    | zero =>
      rw [m.uwk_walk_leaf0_of D orc s hp vpn acc check mxr sum base false w ok rd hinv
        (uwk_leaf_of_rwx _ hrwx) (hN hne) hperm']
      have ha : pageAligned 0 (ptePpn w) := by simp [pageAligned]
      simp only [ha, not_true, ite_false, Bool.false_or, PagingMode.userPageOut, PagingMode.pageOut,
        pagePpn_zero, PagingMode.kptWalkOut, uwkOut]
    | succ i =>
      rw [m.uwk_walk_super_of D orc s hp vpn acc check mxr sum base _ ⟨Nat.succ_pos _, hl⟩
        false w ok rd hinv (uwk_leaf_of_rwx _ hrwx) (hN hne) hperm']

/-- The walk on an ordinary owned user table. The abstract permission
access may differ from the actual access, as for a prefetch. -/
theorem PagingMode.uwk_pt_walk_pages_of (m : PagingMode) (D : UFoot) (orc : UOrc) (s : UWSt)
    (hp : UwkPins D s.file) (lvl : Nat) (hl : lvl ≤ m.rootLevel)
    (t : PTree) (hwf : t.wfUserPages lvl) (hm : uwkTreeMem s.mm t lvl) (vpn : BitVec m.vpnBits)
    (acc check : MemoryAccessType mem_payload) (mxr sum : Bool)
    (hperm : ∀ w, (uwkR w || !uwkW w) = true →
      runRW D orc s (check_PTE_permission acc .User .S_Stage mxr sum (uwkFl w) (uwkExt w) ()) =
        some (uwkPerm check mxr w, s, orc))
    (hN : ∀ addr w, t.walk lvl vpn = some (addr, w) → _get_PTE_Ext_N (uwkExt w) = 0#1) :
    runRW D orc s (Functions.pt_walk m.width vpn acc .User mxr sum t.base lvl false .S_Stage ()) =
      some (m.userPageRes vpn check mxr (t.leafLevel lvl vpn) (t.walk lvl vpn), s, orc) := by
  induction lvl generalizing t with
  | zero =>
    obtain ⟨-, h⟩ := hwf (vpnIdx vpn 0)
    obtain ⟨ok, rd⟩ := uwk_mem_self hm (vpnIdx vpn 0)
    simp only [PTree.walk, PTree.leafLevel, PTree.path, List.length_singleton, Nat.sub_self]
    apply m.userPageSlot D orc s hp 0 hl t.base vpn _ ok rd h acc check mxr sum hperm
    intro hne
    apply hN (pteAddr t.base (vpnIdx vpn 0))
    simp only [PTree.walk, hne, ite_false]
  | succ lvl ih =>
    have he := hwf (vpnIdx vpn (lvl + 1))
    obtain ⟨ok, rd⟩ := uwk_mem_self hm (vpnIdx vpn (lvl + 1))
    cases hk : t.kids (vpnIdx vpn (lvl + 1)) with
    | none =>
      rw [hk] at he
      simp only [PTree.walk, PTree.leafLevel, PTree.path, hk, List.length_singleton, Nat.succ_sub_one]
      apply m.userPageSlot D orc s hp _ hl t.base vpn _ ok rd he acc check mxr sum hperm
      intro hne
      apply hN (pteAddr t.base (vpnIdx vpn (lvl+1)))
      simp only [PTree.walk, hk, hne, ite_false]
    | some c =>
      rw [hk] at he
      obtain ⟨he, hwfc⟩ := he
      rw [he] at rd
      apply m.uwk_walk_ptr D orc s hp vpn acc mxr sum t.base _ ⟨Nat.succ_pos _, hl⟩ false _ ok rd
        (uwk_inv_kPtr _) (uwk_nonleaf_kPtr _)
      rw [uwk_ppn_kPtr, uwk_G_kPtr, Bool.or_false]
      have hw : t.walk (lvl + 1) vpn = c.walk lvl vpn := by simp only [PTree.walk, hk]
      rw [hw] at hN ⊢
      simp only [PTree.leafLevel, PTree.path, hk, List.length_cons, Nat.succ_sub_succ_eq_sub]
      exact ih (by omega) c hwfc (uwk_mem_kid hm _ hk) hN

/-- A user access on a well-formed, owned mixed-size page table.
The walk leaves memory unchanged. A/D updates happen on the miss path. -/
theorem PagingMode.uwk_pt_walk_pages (m : PagingMode) (D : UFoot) (orc : UOrc) (s : UWSt)
    (hp : UwkPins D s.file) (t : PTree) (hwf : t.wfUserPages m.rootLevel)
    (hm : uwkTreeMem s.mm t m.rootLevel) (vpn : BitVec m.vpnBits)
    (acc : MemoryAccessType mem_payload) (hacc : utrAcc acc = true) (mxr sum : Bool)
    (hN : ∀ addr w, t.walk m.rootLevel vpn = some (addr, w) → _get_PTE_Ext_N (uwkExt w) = 0#1) :
    runRW D orc s (Functions.pt_walk m.width vpn acc .User mxr sum t.base m.rootLevel false .S_Stage ()) =
      some (m.userPageRes vpn acc mxr (t.leafLevel m.rootLevel vpn) (t.walk m.rootLevel vpn), s, orc) :=
  m.uwk_pt_walk_pages_of D orc s hp m.rootLevel (Nat.le_refl _) t hwf hm vpn acc acc mxr sum
    (fun w => uwk_check_perm D orc s hp w acc hacc mxr sum) hN

end MachCSL
