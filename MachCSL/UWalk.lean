/-
MachCSL: **the Sv39, Sv48 and Sv57 page walks at User privilege over an OWNED table**, as
pure walker facts (`runRW` equations; brief `notes/design-rulings.md`
§2.1 G7, lane U1-P1).  Rocq: `CommonWalk` (the per-level walk, success and
fault), `PtTree`'s entry predicates (`pte_valid`/`pte_invalid`/`pte_leaf`/
`pte_check_ok`), `PtWalkCert` (the `goodmb` twins, here the same equations),
`PtTreeAdue` (the Svadu write-back), `Pt4kWalk`/`PtAdBits` (entry layout).

The walk reads the table's entry words from the owned byte map; everything
the model branches on in an entry word (the flag bits, the extension bits) is
decided by the entry's CLASS, a pure `Bool` of the word (`uwkInv`, the
permission verdict `uwkPerm`), and the class facts are the hypotheses of the
per-level lemmas -- Rocq's `CommonWalk` shape (its `H2i`/`H2nl`/`Hchk0`
hypotheses).  The walk equations are built by `uwk_run` (`UWalkRun`), which
uses the sub-walk facts proved here (`uwk_read_pte`, `uwk_pte_is_invalid`,
`uwk_check_perm`, the level lemmas) instead of re-walking.

The configuration the walk reads (`misa`, `menvcfg`, the PMP and PMA tables,
the HTIF base) is xv6's frozen user-time configuration, stated as file
values of the walker state (`UwkPins`), never as register rules (D52).
-/
import MachCSL.UWalkPte

namespace MachCSL

variable [platform : Board] [TorRam]
open Sail
open Sail.ArchSem (FreeM InstructionEffect)
open LeanRV64D LeanRV64D.Functions

/-! ## §1 The entry word's class -/

-- `uwkFl`, `uwkExt`, `ptePpn`, `uwkInv` live in `MachCSL.PteClass`.

/-- The PBMT encodings the model accepts. -/
theorem uwk_pbmt_matches (x : BitVec 2) : page_based_mem_type_forwards_matches x = (x != 3#2) := by
  revert x; decide

/-- The four access flags the permission check reads. -/
abbrev uwkU (w : BitVec 64) : Bool := bit_to_bool (_get_PTE_Flags_U (uwkFl w))
abbrev uwkR (w : BitVec 64) : Bool := bit_to_bool (_get_PTE_Flags_R (uwkFl w))
abbrev uwkW (w : BitVec 64) : Bool := bit_to_bool (_get_PTE_Flags_W (uwkFl w))
abbrev uwkX (w : BitVec 64) : Bool := bit_to_bool (_get_PTE_Flags_X (uwkFl w))

/-- The access a leaf grants at User (the model's `access_ok`, `MXR` folded
into `R`), for the user access kinds. -/
def uwkAccOk (acc : MemoryAccessType mem_payload) (mxr : Bool) (w : BitVec 64) : Bool :=
  match acc with
  | .LoadExecute _ => uwkX w
  | .Load _ => uwkR w || (uwkX w && mxr)
  | .LoadReserved _ => uwkR w || (uwkX w && mxr)
  | .Store _ => uwkW w
  | .StoreConditional _ => uwkW w
  | .Atomic _ => uwkW w && (uwkR w || (uwkX w && mxr))
  | .InstructionFetch _ => uwkX w
  | .CacheAccess _ => false

/-- Whether a leaf grants the access at User. -/
def uwkPermOk (acc : MemoryAccessType mem_payload) (mxr : Bool) (w : BitVec 64) : Bool :=
  uwkU w && uwkAccOk acc mxr w

/-- **Rocq `pte_check_ok`**: the permission verdict at User. -/
def uwkPerm (acc : MemoryAccessType mem_payload) (mxr : Bool) (w : BitVec 64) : PTE_Check :=
  if uwkPermOk acc mxr w then .PTE_Check_Success () else .PTE_Check_Failure ((), .PTE_No_Permission ())

theorem uwk_bit_to_bool (x : BitVec 1) : bit_to_bool x = (x == 1#1) := by
  revert x; decide

-- Lean's short-circuit operators match on a Boolean. Expose the two
-- branches to the walker so it can merge their symbolic results.
theorem uwk_orM (x y : SailM Bool) :
    (x <||> y) = (do if ← x then pure true else y) := by
  unfold orM
  congr 1
  funext b
  cases b <;> rfl

theorem uwk_andM (x y : SailM Bool) :
    (x <&&> y) = (do if ← x then y else pure false) := by
  unfold andM
  congr 1
  funext b
  cases b <;> rfl

theorem uwk_napot (D : UFoot) (orc : UOrc) (s : UWSt) (hp : UwkPins D s.file) :
    runRW D orc s (currentlyEnabled .Ext_Svnapot) = some (true, s, orc) := by
  uwk_pins hp
  uwk_run -bv
  try rw [hartSupports.eq_def]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **Rocq `pte_valid`/`pte_invalid` as one equation**: `pte_is_invalid`
answers `uwkInv`. -/
theorem uwk_pte_is_invalid (D : UFoot) (orc : UOrc) (s : UWSt) (hp : UwkPins D s.file) (w : BitVec 64) :
    runRW D orc s (pte_is_invalid (uwkFl w) (uwkExt w) .S_Stage) = some (uwkInv w, s, orc) := by
  uwk_pins hp
  have hres : pte_reserved_bits_must_be_zero = true := by decide
  unfold pte_is_invalid
  simp only [hres, uwk_orM, uwk_andM]
  -- the short-circuit chain branches on the entry's (symbolic) bits: walk
  -- both arms of each and merge them (one walk; splitting the goal per
  -- branch walked the shared tail once per path, 29 paths: 4.5 s -> 1.4 s),
  -- then ONE leaf: the merged `if` against `uwkInv`
  uwk_run -bv +merge
  all_goals
    -- the leaf is a pure bit fact: drop the pins first, or the leaf's
    -- `simp … at *` and `bv_decide` carry them
    clear hDmisa hDmenv hDpmpc hDpmpa hDpma hDhart hDhtif hmisa hmenv hpmp0 hpma hhtif hres hp
    simp only [Option.some.injEq, Prod.mk.injEq, and_true, uwkInv, uwk_pbmt_matches, pte_is_non_leaf,
      LeanRV64D.not] at *
    simp only [_get_PTE_Flags_V, _get_PTE_Flags_R, _get_PTE_Flags_W, _get_PTE_Flags_X, _get_PTE_Flags_A,
      _get_PTE_Flags_D, _get_PTE_Flags_U, _get_PTE_Ext_PBMT, _get_PTE_Ext_reserved,
      _get_PTE_Ext_N, _get_PTE_Ext_RSW_60t59b, _update_PTE_Ext_RSW_60t59b,
      Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', _get_MEnvcfg_SSE, menvcfgS, zeros, BitVec.zero,
      Mk_PTE_Flags, Sail.BitVec.extractLsb] at *
    simp only [show hartSupports .Ext_Zicsr = true by rw [hartSupports.eq_def]]
    bv_decide

/-- The permission check's assertion holds on a word that is not `W` without `R`. -/
theorem uwk_perm_assert (R W X : Bool) (h : (R || !W) = true) :
    zopz0zJzJzK W (R || LeanRV64D.not X) = true := by
  revert h; cases R <;> cases W <;> cases X <;> decide

/-- ... and the shadow-stack arm (`!R && W && !X`) is not taken. -/
theorem uwk_perm_noss (R W X : Bool) (h : (R || !W) = true) :
    (LeanRV64D.not R && (W && LeanRV64D.not X)) = false := by
  revert h; cases R <;> cases W <;> cases X <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **Rocq `pte_check_ok`**: the permission check at User answers `uwkPerm`,
on a leaf that is not `W` without `R` (such a word is invalid, `uwkInv`, and
never reaches the check). -/
theorem uwk_check_perm (D : UFoot) (orc : UOrc) (s : UWSt) (hp : UwkPins D s.file) (w : BitVec 64)
    (acc : MemoryAccessType mem_payload) (hacc : utrAcc acc = true) (mxr sum : Bool)
    (hrw : (uwkR w || !uwkW w) = true) :
    runRW D orc s (check_PTE_permission acc .User .S_Stage mxr sum (uwkFl w) (uwkExt w) ()) =
      some (uwkPerm acc mxr w, s, orc) := by
  uwk_pins hp
  unfold uwkPerm uwkPermOk uwkAccOk
  rcases acc with p | p | ⟨_, _, p⟩ | p | ⟨_, _, p⟩ | ⟨_, _, _, p, q⟩ | _ | c <;>
    (try cases p) <;> (try cases q) <;> simp [utrAcc] at hacc
  -- the check is a function of the four flag bits and `mxr`: decide the
  -- assertion and the shadow-stack arm once from `hrw`, name the bits, and
  -- evaluate each of the 32 closed programs by `rfl` (no stepper)
  all_goals
    unfold check_PTE_permission
    simp only [uwkU, uwkR, uwkW, uwkX] at *
    simp only [uwk_perm_assert _ _ (bit_to_bool (_get_PTE_Flags_X (uwkFl w))) hrw,
      uwk_perm_noss _ _ (bit_to_bool (_get_PTE_Flags_X (uwkFl w))) hrw, Bool.false_eq_true, ite_false]
    obtain ⟨U, hU⟩ : ∃ U, bit_to_bool (_get_PTE_Flags_U (uwkFl w)) = U := ⟨_, rfl⟩
    obtain ⟨R, hR⟩ : ∃ R, bit_to_bool (_get_PTE_Flags_R (uwkFl w)) = R := ⟨_, rfl⟩
    obtain ⟨W, hW⟩ : ∃ W, bit_to_bool (_get_PTE_Flags_W (uwkFl w)) = W := ⟨_, rfl⟩
    obtain ⟨X, hX⟩ : ∃ X, bit_to_bool (_get_PTE_Flags_X (uwkFl w)) = X := ⟨_, rfl⟩
    simp only [hU, hR, hW, hX]
    clear hU hR hW hX hrw
    cases U <;> cases R <;> cases W <;> cases X <;> cases mxr <;> rfl

set_option hygiene false in
macro "uwk_level_read" : tactic => `(tactic| (
    rw [Functions.pt_walk]
    have hr' := uwk_read_pte D orc s hp _ hok w hr
    simp only [PagingMode.width, Nat.reduceAdd, Functions.pagesize_bits, translate_PTE_addr]
    sail_norm
    simp only [utr_assert_true, pteAddr_add]
    try sail_norm
    simp only [runRW_bind]
    erw [hr']
    simp only [Option.bind_some]
    try sail_norm

    have hi := uwk_pte_is_invalid D orc s hp w))

set_option hygiene false in
macro "uwk_level_valid" : tactic => `(tactic| (
    uwk_level_read
    simp only [hN]
    sail_norm
    simp only [runRW_bind]
    erw [hi]
    simp only [hinv, Option.bind_some]
    sail_norm
    erw [hnl]
    sail_norm))

/-! ## §3 The walk, level by level (Rocq `CommonWalk` §UserWalk/§UserWalkFault) -/

/-- The global bit an entry contributes. -/
def uwkG (w : BitVec 64) : Bool := _get_PTE_Flags_G (uwkFl w) == 1#1

/-- The walk's report for a level-0 leaf. -/
def uwkOut (w : BitVec 64) (addr : BitVec 64) (g : Bool) (m : PagingMode := .sv39) : PTW_Output m.width :=
  { ppn := ptePpn w, pte := w, pteAddr := .Physaddr addr, level := 0, pbmt := .PBMT_PMA, global := g }

/-- A valid entry is not `W` without `R` (so the permission check's
assertion holds). -/
theorem uwk_rw_of_valid (w : BitVec 64) (h : uwkInv w = false) : (uwkR w || !uwkW w) = true := by
  revert h
  simp only [uwkInv, uwkR, uwkW, pte_is_non_leaf, uwk_bit_to_bool, _get_PTE_Flags_V,
    _get_PTE_Flags_R, _get_PTE_Flags_W, _get_PTE_Flags_X, _get_PTE_Flags_A, _get_PTE_Flags_D,
    _get_PTE_Flags_U, _get_PTE_Ext_PBMT, _get_PTE_Ext_reserved, _get_PTE_Ext_N, Mk_PTE_Flags, Sail.BitVec.extractLsb]
  bv_decide

/-- The zero entry is invalid. -/
theorem uwk_inv_zero : uwkInv 0#64 = true := by decide

/-- A pointer entry is a valid non-leaf, not global. -/
theorem uwk_inv_kPtr (b : BitVec 44) : uwkInv (kPtr b) = false := by
  simp only [uwkInv, kPtr, mkPte, ptrFlags, pte_is_non_leaf, _get_PTE_Flags_V, _get_PTE_Flags_R,
    _get_PTE_Flags_W, _get_PTE_Flags_X, _get_PTE_Flags_A, _get_PTE_Flags_D, _get_PTE_Flags_U,
    _get_PTE_Ext_PBMT, _get_PTE_Ext_reserved, _get_PTE_Ext_N, Mk_PTE_Flags, Sail.BitVec.extractLsb, ext_bits_of_PTE,
    Mk_PTE_Ext, Sail.BitVec.length]
  bv_decide

theorem uwk_nonleaf_kPtr (b : BitVec 44) : pte_is_non_leaf (uwkFl (kPtr b)) = true := by
  simp only [kPtr, mkPte, ptrFlags, pte_is_non_leaf, _get_PTE_Flags_R, _get_PTE_Flags_W, _get_PTE_Flags_X,
    Mk_PTE_Flags, Sail.BitVec.extractLsb]
  bv_decide

theorem uwk_G_kPtr (b : BitVec 44) : uwkG (kPtr b) = false := by
  simp only [uwkG, kPtr, mkPte, ptrFlags, _get_PTE_Flags_G, Mk_PTE_Flags, Sail.BitVec.extractLsb]
  bv_decide

theorem uwk_ppn_kPtr (b : BitVec 44) : ptePpn (kPtr b) = b := by
  simp only [ptePpn, kPtr, mkPte]; bv_decide

/-- A leaf (some of `R`/`W`/`X`) is not a pointer. -/
theorem uwk_leaf_of_rwx (w : BitVec 64) (h : w &&& 0xE#64 ≠ 0#64) : pte_is_non_leaf (uwkFl w) = false := by
  revert h
  simp only [pte_is_non_leaf, _get_PTE_Flags_R, _get_PTE_Flags_W, _get_PTE_Flags_X, Mk_PTE_Flags,
    Sail.BitVec.extractLsb]
  bv_decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **An invalid entry, at any level** (Rocq `exec_pt_walk_user_l2_invalid`,
`exec_rec_walk_l1_invalid`, `exec_rec_walk_leaf_invalid`): the walk stops
with `PTW_Invalid_PTE`; the state does not move. -/
theorem PagingMode.uwk_walk_inv (m : PagingMode) (D : UFoot) (orc : UOrc) (s : UWSt) (hp : UwkPins D s.file) (vpn : BitVec m.vpnBits)
    (acc : MemoryAccessType mem_payload) (mxr sum : Bool) (base : BitVec 44) (lvl : Nat) (hl : lvl ≤ m.rootLevel)
    (g : Bool) (w : BitVec 64)
    (hok : pteAddrOk (pteAddr base (vpnIdx vpn lvl))) (hr : bmRead s.mm (pteAddr base (vpnIdx vpn lvl)) 8 = some w)
    (hinv : uwkInv w = true) :
    runRW D orc s (Functions.pt_walk m.width vpn acc .User mxr sum base lvl g .S_Stage ()) = some (.Err (.PTW_Invalid_PTE (), ()), s, orc) := by
  uwk_pins hp
  cases m <;> simp only [PagingMode.rootLevel] at hl
  all_goals obtain rfl | rfl | rfl | rfl | rfl : lvl = 0 ∨ lvl = 1 ∨ lvl = 2 ∨ lvl = 3 ∨ lvl = 4 := by omega
  all_goals try (exfalso; omega)
  all_goals
    uwk_level_read
    have hn := uwk_napot D orc s hp
    by_cases hN : (_get_PTE_Ext_N (ext_bits_of_PTE w) == 1#1) = true <;>
      simp only [hN, ↓reduceIte] <;> sail_norm
  all_goals
    simp only [runRW_bind, hn, Option.bind_some]
    try sail_norm
    try simp only [runRW_bind]
    erw [hi]
    simp only [hinv, Bool.true_or, Option.bind_some]
    try sail_norm
    try rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **A pointer entry above level 0** (Rocq `exec_pt_walk_user_sub`,
`exec_rec_walk_l1_sub`): the walk continues one level down, at the page the
entry names, with the entry's global bit; the state does not move. -/
theorem PagingMode.uwk_walk_ptr (m : PagingMode) (D : UFoot) (orc : UOrc) (s : UWSt) (hp : UwkPins D s.file) (vpn : BitVec m.vpnBits)
    (acc : MemoryAccessType mem_payload) (mxr sum : Bool) (base : BitVec 44) (lvl : Nat) (hl : 0 < lvl ∧ lvl ≤ m.rootLevel)
    (g : Bool) (w : BitVec 64)
    (hok : pteAddrOk (pteAddr base (vpnIdx vpn lvl))) (hr : bmRead s.mm (pteAddr base (vpnIdx vpn lvl)) 8 = some w)
    (hinv : uwkInv w = false) (hnl : pte_is_non_leaf (uwkFl w) = true)
    (r : Option (Result (PTW_Output m.width × Unit) (PTW_Error × Unit) × UWSt × UOrc))
    (hsub : runRW D orc s (Functions.pt_walk m.width vpn acc .User mxr sum (ptePpn w) (lvl - 1) (g || uwkG w) .S_Stage ()) = r) :
    runRW D orc s (Functions.pt_walk m.width vpn acc .User mxr sum base lvl g .S_Stage ()) = r := by
  uwk_pins hp
  have hN : _get_PTE_Ext_N (ext_bits_of_PTE w) = 0#1 := by
    rcases bv1_cases (_get_PTE_Ext_N (uwkExt w)) with h0 | h1
    · exact h0
    · simp [uwkInv, hnl, h1] at hinv
  cases m <;> simp only [PagingMode.rootLevel] at hl
  all_goals obtain rfl | rfl | rfl | rfl : lvl = 1 ∨ lvl = 2 ∨ lvl = 3 ∨ lvl = 4 := by omega
  all_goals try (exfalso; omega)
  all_goals
    uwk_level_valid
    simp only [runRW_bind]
    erw [hsub]
    cases r <;> rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **A leaf at level 0** (Rocq `exec_rec_walk_leaf` +
`exec_check_leaf_pte_leaf0`, and `exec_rec_walk_leaf_noperm`): a granting
leaf reports its page (no NAPOT, `PBMT_PMA`), a denying one faults with
`PTW_No_Permission`; the state does not move. -/
theorem PagingMode.uwk_walk_leaf0_of (m : PagingMode) (D : UFoot) (orc : UOrc) (s : UWSt) (hp : UwkPins D s.file) (vpn : BitVec m.vpnBits)
    (acc check : MemoryAccessType mem_payload) (mxr sum : Bool) (base : BitVec 44)
    (g : Bool) (w : BitVec 64)
    (hok : pteAddrOk (pteAddr base (vpnIdx vpn 0))) (hr : bmRead s.mm (pteAddr base (vpnIdx vpn 0)) 8 = some w)
    (hinv : uwkInv w = false) (hnl : pte_is_non_leaf (uwkFl w) = false) (hN : _get_PTE_Ext_N (uwkExt w) = 0#1)
    (hperm : runRW D orc s (check_PTE_permission acc .User .S_Stage mxr sum (uwkFl w) (uwkExt w) ()) =
      some (uwkPerm check mxr w, s, orc)) :
    runRW D orc s (Functions.pt_walk m.width vpn acc .User mxr sum base 0 g .S_Stage ()) =
      some (if uwkPermOk check mxr w then
          .Ok (uwkOut w (pteAddr base (vpnIdx vpn 0)) (g || uwkG w) m, ())
        else .Err (.PTW_No_Permission (), ()), s, orc) := by
  uwk_pins hp
  cases m <;> uwk_level_valid <;> simp only [runRW_bind] <;> erw [hperm]
  all_goals cases hok' : uwkPermOk check mxr w <;> simp only [Option.bind_some, uwkPerm, hok', ↓reduceIte] <;> sail_norm
  all_goals try rfl
  all_goals
    simp only [runRW_bind, uwk_napot D orc s hp, Option.bind_some, utr_readReg D orc s _ hDmenv, hmenv]
    sail_norm
    have hppn : BitVec.setWidth 44 (BitVec.setWidth 45 (PPN_of_PTE w)) = ptePpn w := by
      change BitVec.setWidth 44 (BitVec.setWidth 45 (ptePpn w)) = _
      bv_decide
    simp only [hppn]
    rfl

theorem PagingMode.uwk_walk_leaf0 (m : PagingMode) (D : UFoot) (orc : UOrc) (s : UWSt) (hp : UwkPins D s.file) (vpn : BitVec m.vpnBits)
    (acc : MemoryAccessType mem_payload) (hacc : utrAcc acc = true) (mxr sum : Bool) (base : BitVec 44)
    (g : Bool) (w : BitVec 64)
    (hok : pteAddrOk (pteAddr base (vpnIdx vpn 0))) (hr : bmRead s.mm (pteAddr base (vpnIdx vpn 0)) 8 = some w)
    (hinv : uwkInv w = false) (hnl : pte_is_non_leaf (uwkFl w) = false) (hN : _get_PTE_Ext_N (uwkExt w) = 0#1) :
    runRW D orc s (Functions.pt_walk m.width vpn acc .User mxr sum base 0 g .S_Stage ()) =
      some (if uwkPermOk acc mxr w then
          .Ok (uwkOut w (pteAddr base (vpnIdx vpn 0)) (g || uwkG w) m, ())
        else .Err (.PTW_No_Permission (), ()), s, orc) :=
  m.uwk_walk_leaf0_of D orc s hp vpn acc acc mxr sum base g w hok hr hinv hnl hN
    (uwk_check_perm D orc s hp w acc hacc mxr sum (uwk_rw_of_valid w hinv))

abbrev uwk_walk_inv := PagingMode.sv39.uwk_walk_inv
abbrev uwk_walk_ptr := PagingMode.sv39.uwk_walk_ptr
abbrev uwk_walk_leaf0 := PagingMode.sv39.uwk_walk_leaf0

/-! ## §4 The walk of an owned table (Rocq `exec_pt_walk_user` and the
fault walks, composed over the tree) -/

/-- The owned byte map holds the table: every entry of every page is an
aligned RAM word the map holds (Rocq `pt_slot_mem`, pure). -/
def uwkTreeMem (mm : BMap) (t : PTree) (lvl : Nat := 2) : Prop :=
  ∀ a v, (a, v) ∈ t.entries lvl → pteAddrOk a ∧ bmRead mm a 8 = some v

/-- What the walk reports, from the tree's walk (`PTree.walk`): a blocked
`vpn` and an invalid leaf fault with `PTW_Invalid_PTE`, a denying leaf with
`PTW_No_Permission`, a granting leaf reports its page. -/
def PagingMode.uwkWalkRes (m : PagingMode) (acc : MemoryAccessType mem_payload) (mxr : Bool) :
    Option (BitVec 64 × BitVec 64) → Result (PTW_Output m.width × Unit) (PTW_Error × Unit)
  | none => .Err (.PTW_Invalid_PTE (), ())
  | some (addr, w) =>
    if uwkInv w then .Err (.PTW_Invalid_PTE (), ())
    else if uwkPermOk acc mxr w then .Ok (uwkOut w addr (uwkG w) m, ())
    else .Err (.PTW_No_Permission (), ())

abbrev uwkWalkRes := PagingMode.sv39.uwkWalkRes

theorem uwk_mem_self {mm : BMap} {t : PTree} {lvl : Nat} (hm : uwkTreeMem mm t lvl) (i : BitVec 9) :
    pteAddrOk (pteAddr t.base i) ∧ bmRead mm (pteAddr t.base i) 8 = some (t.ents i) :=
  hm _ _ (PTree.self_mem_entries lvl t i)

theorem uwk_mem_kid1 {mm : BMap} {t c1 : PTree} (hm : uwkTreeMem mm t) (i2 : BitVec 9)
    (hk : t.kids i2 = some c1) (i : BitVec 9) :
    pteAddrOk (pteAddr c1.base i) ∧ bmRead mm (pteAddr c1.base i) 8 = some (c1.ents i) :=
  hm _ _ (PTree.kid_mem_entries 1 t c1 i2 hk _ (PTree.self_mem_entries 1 c1 i))

theorem uwk_mem_kid0 {mm : BMap} {t c1 c0 : PTree} (hm : uwkTreeMem mm t) (i2 i1 : BitVec 9)
    (hk2 : t.kids i2 = some c1) (hk1 : c1.kids i1 = some c0) (i : BitVec 9) :
    pteAddrOk (pteAddr c0.base i) ∧ bmRead mm (pteAddr c0.base i) 8 = some (c0.ents i) :=
  hm _ _ (PTree.kid_mem_entries 1 t c1 i2 hk2 _
    (PTree.kid_mem_entries 0 c1 c0 i1 hk1 _ (PTree.self_mem_entries 0 c0 i)))

/-- Read the subtree by restricting the ownership hypothesis to its entries. -/
theorem uwk_mem_kid {mm : BMap} {t c : PTree} {lvl : Nat} (hm : uwkTreeMem mm t (lvl + 1))
    (i : BitVec 9) (hk : t.kids i = some c) : uwkTreeMem mm c lvl :=
  fun _ _ h => hm _ _ (PTree.kid_mem_entries lvl t c i hk _ h)

/-- Induction over the remaining levels of the generated S-stage walk.
The abstract access used to classify permissions may differ from the
instruction's access, so the proof covers prefetches as well. -/
theorem PagingMode.uwk_pt_walk_of (m : PagingMode) (D : UFoot) (orc : UOrc) (s : UWSt)
    (hp : UwkPins D s.file) (lvl : Nat) (hl : lvl ≤ m.rootLevel)
    (t : PTree) (hwf : t.wfU lvl) (hm : uwkTreeMem s.mm t lvl) (vpn : BitVec m.vpnBits)
    (acc check : MemoryAccessType mem_payload) (mxr sum : Bool)
    (hperm : ∀ w, (uwkR w || !uwkW w) = true →
      runRW D orc s (check_PTE_permission acc .User .S_Stage mxr sum (uwkFl w) (uwkExt w) ()) =
        some (uwkPerm check mxr w, s, orc))
    (hN : ∀ addr w, t.walk lvl vpn = some (addr, w) → _get_PTE_Ext_N (uwkExt w) = 0#1) :
    runRW D orc s (Functions.pt_walk m.width vpn acc .User mxr sum t.base lvl false .S_Stage ()) =
      some (m.uwkWalkRes check mxr (t.walk lvl vpn), s, orc) := by
  induction lvl generalizing t with
  | zero =>
    obtain ⟨-, h⟩ := hwf (vpnIdx vpn 0)
    obtain ⟨ok, rd⟩ := uwk_mem_self hm (vpnIdx vpn 0)
    rcases h with he | ⟨hv, hrwx⟩
    · rw [he] at rd
      rw [m.uwk_walk_inv D orc s hp vpn acc mxr sum t.base 0 hl false _ ok rd uwk_inv_zero]
      simp only [PTree.walk, he, ite_true, PagingMode.uwkWalkRes]
    · have hne : t.ents (vpnIdx vpn 0) ≠ 0#64 := by
        intro h; rw [h] at hv; exact absurd hv (by decide)
      have hw : t.walk 0 vpn = some (pteAddr t.base (vpnIdx vpn 0), t.ents (vpnIdx vpn 0)) := by
        simp only [PTree.walk, hne, ite_false]
      rw [hw]
      cases hinv : uwkInv (t.ents (vpnIdx vpn 0))
      · rw [m.uwk_walk_leaf0_of D orc s hp vpn acc check mxr sum t.base false _ ok rd hinv
            (uwk_leaf_of_rwx _ hrwx) (hN _ _ hw) (hperm _ (uwk_rw_of_valid _ hinv))]
        simp only [PagingMode.uwkWalkRes, hinv, Bool.false_or, Bool.false_eq_true, ite_false]
      · rw [m.uwk_walk_inv D orc s hp vpn acc mxr sum t.base 0 hl false _ ok rd hinv]
        simp only [PagingMode.uwkWalkRes, hinv, ite_true]
  | succ lvl ih =>
    have he := hwf (vpnIdx vpn (lvl + 1))
    obtain ⟨ok, rd⟩ := uwk_mem_self hm (vpnIdx vpn (lvl + 1))
    cases hk : t.kids (vpnIdx vpn (lvl + 1)) with
    | none =>
      rw [hk] at he
      rw [he] at rd
      rw [m.uwk_walk_inv D orc s hp vpn acc mxr sum t.base _ hl false _ ok rd uwk_inv_zero]
      simp only [PTree.walk, hk, he, ite_true, PagingMode.uwkWalkRes]
    | some c =>
      rw [hk] at he
      obtain ⟨he, hwfc⟩ := he
      rw [he] at rd
      apply m.uwk_walk_ptr D orc s hp vpn acc mxr sum t.base _ ⟨Nat.succ_pos _, hl⟩ false _ ok rd
        (uwk_inv_kPtr _) (uwk_nonleaf_kPtr _)
      rw [uwk_ppn_kPtr, uwk_G_kPtr, Bool.or_false]
      have hw : t.walk (lvl + 1) vpn = c.walk lvl vpn := by simp only [PTree.walk, hk]
      rw [hw] at hN ⊢
      exact ih (by omega) c hwfc (uwk_mem_kid hm _ hk) hN

/-- A user access on a well-formed, owned 4 KiB page table.
The walk leaves memory unchanged. A/D updates happen on the miss path. -/
theorem PagingMode.uwk_pt_walk (m : PagingMode) (D : UFoot) (orc : UOrc) (s : UWSt)
    (hp : UwkPins D s.file) (t : PTree) (hwf : t.wfU m.rootLevel)
    (hm : uwkTreeMem s.mm t m.rootLevel) (vpn : BitVec m.vpnBits)
    (acc : MemoryAccessType mem_payload) (hacc : utrAcc acc = true) (mxr sum : Bool)
    (hN : ∀ addr w, t.walk m.rootLevel vpn = some (addr, w) → _get_PTE_Ext_N (uwkExt w) = 0#1) :
    runRW D orc s (Functions.pt_walk m.width vpn acc .User mxr sum t.base m.rootLevel false .S_Stage ()) =
      some (m.uwkWalkRes acc mxr (t.walk m.rootLevel vpn), s, orc) :=
  m.uwk_pt_walk_of D orc s hp m.rootLevel (Nat.le_refl _) t hwf hm vpn acc acc mxr sum
    (fun w => uwk_check_perm D orc s hp w acc hacc mxr sum) hN

abbrev uwk_pt_walk := PagingMode.sv39.uwk_pt_walk

end MachCSL
