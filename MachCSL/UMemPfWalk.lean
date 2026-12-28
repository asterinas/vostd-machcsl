/-
Sv39, Sv48 and Sv57 page walks and TLB hits for user-mode prefetches

On valid leaves, PREFETCH.R, PREFETCH.W and PREFETCH.I check the same
permissions as load, store and instruction fetch respectively. S-stage
prefetches set neither the accessed bit nor the dirty bit. A permitted hit
keeps the cached entry and all memory bytes unchanged.
-/
import MachCSL.UTlb
import MachCSL.UMemCbo

namespace MachCSL

variable [platform : Board] [TorRam]

open Sail
open Sail.ArchSem (InstructionEffect)
open LeanRV64D LeanRV64D.Functions

/-- The plain access a prefetch is checked as. -/
def umePfAcc : cbop_zicbop → MemoryAccessType mem_payload
  | .PREFETCH_R => .Load .Data
  | .PREFETCH_W => .Store .Data
  | .PREFETCH_I => .InstructionFetch ()

/-- **A prefetch sets no `A`/`D` bit.** -/
theorem ume_upd_pf (w : BitVec 64) (c : cbop_zicbop) : update_PTE_Bits w (umoPf c) .S_Stage = pure none := by
  unfold update_PTE_Bits
  simp only [is_prefetch_access]
  sail_norm
  rw [ite_self]
  rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **The prefetch's leaf check is its plain access's** (Rocq `check_ca_eq`),
on a leaf that is not `W` without `R`. -/
theorem ume_check_perm_pf (D : UFoot) (orc : UOrc) (s : UWSt) (hp : UwkPins D s.file) (w : BitVec 64)
    (c : cbop_zicbop) (mxr sum : Bool) (hrw : (uwkR w || !uwkW w) = true) :
    runRW D orc s (check_PTE_permission (umoPf c) .User .S_Stage mxr sum (uwkFl w) (uwkExt w) ()) =
      some (uwkPerm (umePfAcc c) mxr w, s, orc) := by
  unfold uwkPerm uwkPermOk uwkAccOk
  cases c <;> simp only [umePfAcc]
  -- For each prefetch kind, evaluate the four permission flags and MXR.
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

/-- **A prefetch's leaf at level 0**: granted as its plain access is. -/
theorem PagingMode.ume_walk_leaf0_pf (m : PagingMode) (D : UFoot) (orc : UOrc) (s : UWSt) (hp : UwkPins D s.file) (vpn : BitVec m.vpnBits)
    (c : cbop_zicbop) (mxr sum : Bool) (base : BitVec 44) (g : Bool) (w : BitVec 64)
    (hok : pteAddrOk (pteAddr base (vpnIdx vpn 0))) (hr : bmRead s.mm (pteAddr base (vpnIdx vpn 0)) 8 = some w)
    (hinv : uwkInv w = false) (hnl : pte_is_non_leaf (uwkFl w) = false) (hN : _get_PTE_Ext_N (uwkExt w) = 0#1) :
    runRW D orc s (Functions.pt_walk m.width vpn (umoPf c) .User mxr sum base 0 g .S_Stage ()) =
      some (if uwkPermOk (umePfAcc c) mxr w then
          .Ok (uwkOut w (pteAddr base (vpnIdx vpn 0)) (g || uwkG w) m, ())
        else .Err (.PTW_No_Permission (), ()), s, orc) :=
  m.uwk_walk_leaf0_of D orc s hp vpn (umoPf c) (umePfAcc c) mxr sum base g w hok hr hinv hnl hN
    (ume_check_perm_pf D orc s hp w c mxr sum (uwk_rw_of_valid w hinv))

/-- **The walk of an owned user-shaped table, for a prefetch** (U1-P1's
`uwk_pt_walk` at the prefetch's check). -/
theorem PagingMode.ume_pt_walk_pf (m : PagingMode) (D : UFoot) (orc : UOrc) (s : UWSt) (hp : UwkPins D s.file) (t : PTree) (hwf : t.wfU m.rootLevel)
    (hm : uwkTreeMem s.mm t m.rootLevel) (vpn : BitVec m.vpnBits) (c : cbop_zicbop) (mxr sum : Bool)
    (hN : ∀ addr w, t.walk m.rootLevel vpn = some (addr, w) → _get_PTE_Ext_N (uwkExt w) = 0#1) :
    runRW D orc s (Functions.pt_walk m.width vpn (umoPf c) .User mxr sum t.base m.rootLevel false .S_Stage ()) =
      some (m.uwkWalkRes (umePfAcc c) mxr (t.walk m.rootLevel vpn), s, orc) :=
  m.uwk_pt_walk_of D orc s hp m.rootLevel (Nat.le_refl _) t hwf hm vpn (umoPf c) (umePfAcc c) mxr sum
    (fun w => ume_check_perm_pf D orc s hp w c mxr sum) hN

/-- **A prefetch's hit on a denying entry**: `PTW_No_Permission`, nothing
moves. -/
theorem PagingMode.ume_hit_denied_pf (m : PagingMode) (D : UFoot) (orc : UOrc) (s : UWSt) (hp : UwkPins D s.file) (vpn : BitVec m.vpnBits)
    (c : cbop_zicbop) (mxr sum : Bool) (ppn : BitVec 44) (w addr : BitVec 64) (hinv : uwkInv w = false)
    (hperm : uwkPermOk (umePfAcc c) mxr w = false) :
    runRW D orc s (Functions.translate_TLB_hit m.width 0#16 0#14 vpn (umoPf c) .User mxr sum (tlbHash vpn)
      (tlbEntryOf 0#16 vpn ppn w addr) .S_Stage ()) = some (.Err (.PTW_No_Permission (), ()), s, orc) := by
  utlb_check (ume_check_perm_pf D orc s hp w c mxr sum (uwk_rw_of_valid w hinv))
  rfl

/-- **A prefetch's hit on a granting entry**: the cached page; no write-back
(a prefetch sets no bit), the TLB is not written. -/
theorem PagingMode.ume_hit_keep_pf (m : PagingMode) (D : UFoot) (orc : UOrc) (s : UWSt) (hp : UwkPins D s.file) (vpn : BitVec m.vpnBits)
    (c : cbop_zicbop) (mxr sum : Bool) (ppn : BitVec 44) (w addr : BitVec 64) (hinv : uwkInv w = false)
    (hperm : uwkPermOk (umePfAcc c) mxr w = true) :
    runRW D orc s (Functions.translate_TLB_hit m.width 0#16 0#14 vpn (umoPf c) .User mxr sum (tlbHash vpn)
      (tlbEntryOf 0#16 vpn ppn w addr) .S_Stage ()) = some (.Ok (ppn, .PBMT_PMA, ()), s, orc) := by
  utlb_check (ume_check_perm_pf D orc s hp w c mxr sum (uwk_rw_of_valid w hinv))
  erw [uwk_upd_none D orc s addr w (umoPf c) (ume_upd_pf w c)]
  simp only [Option.bind_some, m.tlb_get_ppn_tlbEntryOf]
  rfl

abbrev ume_walk_leaf0_pf := PagingMode.sv39.ume_walk_leaf0_pf
abbrev ume_pt_walk_pf := PagingMode.sv39.ume_pt_walk_pf
abbrev ume_hit_denied_pf := PagingMode.sv39.ume_hit_denied_pf
abbrev ume_hit_keep_pf := PagingMode.sv39.ume_hit_keep_pf

end MachCSL
