import MachCSL.UMemPfWalk
import MachCSL.UPageTlb

/-! User prefetches on mixed-size S-stage mappings. All three access
kinds retain the normal permission checks and leave A/D unchanged. -/

namespace MachCSL

variable [platform : Board] [TorRam]
open Sail LeanRV64D LeanRV64D.Functions

theorem PagingMode.ume_pt_walk_pf_pages (m : PagingMode) (D : UFoot) (orc : UOrc) (s : UWSt) (hp : UwkPins D s.file) (t : PTree) (hwf : t.wfUserPages m.rootLevel)
    (hm : uwkTreeMem s.mm t m.rootLevel) (vpn : BitVec m.vpnBits) (c : cbop_zicbop) (mxr sum : Bool)
    (hN : ∀ addr w, t.walk m.rootLevel vpn = some (addr, w) → _get_PTE_Ext_N (uwkExt w) = 0#1) :
    runRW D orc s (Functions.pt_walk m.width vpn (umoPf c) .User mxr sum t.base m.rootLevel false .S_Stage ()) =
      some (m.userPageRes vpn (umePfAcc c) mxr (t.leafLevel m.rootLevel vpn)
        (t.walk m.rootLevel vpn), s, orc) :=
  m.uwk_pt_walk_pages_of D orc s hp m.rootLevel (Nat.le_refl _) t hwf hm vpn (umoPf c) (umePfAcc c) mxr sum
    (fun w => ume_check_perm_pf D orc s hp w c mxr sum) hN

theorem PagingMode.ume_hit_pf_pages (m : PagingMode) (D : UFoot) (orc : UOrc) (s : UWSt)
    (hp : UwkPins D s.file) (fill vpn : BitVec m.vpnBits) (lvl : Nat) (hl : lvl ≤ m.rootLevel)
    (c : cbop_zicbop) (mxr sum : Bool)
    (w cached addr : BitVec 64) (hinv : uwkInv cached = false) :
    runRW D orc s (Functions.translate_TLB_hit m.width 0#16 0#14 vpn (umoPf c) .User mxr sum (tlbHash vpn)
      (userPageEntry lvl fill w cached addr) .S_Stage ()) =
        some (if uwkPermOk (umePfAcc c) mxr cached then .Ok (pagePpn lvl (ptePpn w) vpn, .PBMT_PMA, ())
          else .Err (.PTW_No_Permission (), ()), s, orc) :=
  m.userPage_hit_of D orc s hp fill vpn lvl hl (umoPf c) (umePfAcc c) mxr sum w cached addr hinv
    (ume_check_perm_pf D orc s hp cached c mxr sum (uwk_rw_of_valid cached hinv)) (ume_upd_pf cached c)

end MachCSL
