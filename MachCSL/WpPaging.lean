import MachCSL.Paging
import LeanRV64D.Vmem

/-! RV64 S-stage entry points to the generated Sail model. On every supported
mode PPNs have 44 bits and PTEs have 64 bits. Keeping those types explicit
lets the client proofs vary only the VPN width and root level. -/

namespace MachCSL

open Sail LeanRV64D LeanRV64D.Functions

/-- `pt_walk` for RV64 with the root typed plainly. -/
noncomputable def PagingMode.pt_walk (m : PagingMode)
    (vpn : BitVec m.vpnBits) (acc : MemoryAccessType mem_payload) (priv : Privilege)
    (mxr do_sum : Bool) (base : BitVec 44) (level : Nat) (global : Bool) (u : Unit) :
    SailM (Result (PTW_Output m.width × Unit) (PTW_Error × Unit)) :=
  Functions.pt_walk m.width vpn acc priv mxr do_sum base level global .S_Stage u

theorem PagingMode.pt_walk_eq (m : PagingMode)
    (vpn : BitVec m.vpnBits) (acc : MemoryAccessType mem_payload) (priv : Privilege)
    (mxr do_sum : Bool) (base : BitVec 44) (level : Nat) (global : Bool) (u : Unit) :
    Functions.pt_walk m.width vpn acc priv mxr do_sum base level global .S_Stage u =
      m.pt_walk vpn acc priv mxr do_sum base level global u := rfl

/-- What the walk reports for a kernel leaf at level 0. -/
def PagingMode.kptWalkOut (m : PagingMode) (ppn : BitVec 44) (pte addr : BitVec 64) : PTW_Output m.width :=
  { ppn := ppn, pte := pte, pteAddr := physaddr.Physaddr addr, level := 0,
    pbmt := page_based_mem_type.PBMT_PMA, global := false }

/-- `add_to_TLB` for RV64 with the page and entry typed plainly. -/
noncomputable def PagingMode.add_to_TLB (m : PagingMode)
    (asid : BitVec 16) (vpn : BitVec m.vpnBits) (ppn : BitVec 44) (pte : BitVec 64)
    (pteAddr : physaddr) (level : Nat) (global : Bool) : SailM Unit :=
  Functions.add_to_TLB m.width asid 0#14 vpn ppn pte pteAddr .PBMT_PMA level global .S_Stage

theorem PagingMode.add_to_TLB_eq (m : PagingMode)
    (asid : BitVec 16) (vpn : BitVec m.vpnBits) (ppn : BitVec 44) (pte : BitVec 64)
    (pteAddr : physaddr) (level : Nat) (global : Bool) :
    Functions.add_to_TLB m.width asid 0#14 vpn ppn pte pteAddr .PBMT_PMA level global .S_Stage =
      m.add_to_TLB asid vpn ppn pte pteAddr level global := rfl

/-- The S-stage translation functions with their pages and entries typed plainly. -/
noncomputable def PagingMode.translate_TLB_hit (m : PagingMode)
    (asid : BitVec 16) (vpn : BitVec m.vpnBits) (acc : MemoryAccessType mem_payload)
    (priv : Privilege) (mxr do_sum : Bool) (u : Unit) (i : Nat) (ent : TLB_Entry) :
    SailM (Result (BitVec 44 × page_based_mem_type × Unit) (PTW_Error × Unit)) :=
  Functions.translate_TLB_hit m.width asid 0#14 vpn acc priv mxr do_sum i ent .S_Stage u

theorem PagingMode.translate_TLB_hit_eq (m : PagingMode)
    (asid : BitVec 16) (vpn : BitVec m.vpnBits) (acc : MemoryAccessType mem_payload)
    (priv : Privilege) (mxr do_sum : Bool) (u : Unit) (i : Nat) (ent : TLB_Entry) :
    Functions.translate_TLB_hit m.width asid 0#14 vpn acc priv mxr do_sum i ent .S_Stage u =
      m.translate_TLB_hit asid vpn acc priv mxr do_sum u i ent := rfl

noncomputable def PagingMode.translate_TLB_miss (m : PagingMode)
    (asid : BitVec 16) (base : BitVec 44) (vpn : BitVec m.vpnBits)
    (acc : MemoryAccessType mem_payload) (priv : Privilege) (mxr do_sum : Bool) (u : Unit) :
    SailM (Result (BitVec 44 × page_based_mem_type × Unit) (PTW_Error × Unit)) :=
  Functions.translate_TLB_miss m.width asid 0#14 base vpn acc priv mxr do_sum .S_Stage u

theorem PagingMode.translate_TLB_miss_eq (m : PagingMode)
    (asid : BitVec 16) (base : BitVec 44) (vpn : BitVec m.vpnBits)
    (acc : MemoryAccessType mem_payload) (priv : Privilege) (mxr do_sum : Bool) (u : Unit) :
    Functions.translate_TLB_miss m.width asid 0#14 base vpn acc priv mxr do_sum .S_Stage u =
      m.translate_TLB_miss asid base vpn acc priv mxr do_sum u := rfl

noncomputable def PagingMode.translate (m : PagingMode)
    (asid : BitVec 16) (base : BitVec 44) (vpn : BitVec m.vpnBits)
    (acc : MemoryAccessType mem_payload) (priv : Privilege) (mxr do_sum : Bool) (u : Unit) :
    SailM (Result (BitVec 44 × page_based_mem_type × Unit) (PTW_Error × Unit)) :=
  Functions.translate m.width asid 0#14 base vpn acc priv mxr do_sum .S_Stage u

/-- The page number of a canonical RV64 address, as the executor spells it. -/
theorem PagingMode.extract_vpnOf (m : PagingMode) (va : BitVec 64) :
    BitVec.setWidth m.vpnBits
      (BitVec.extractLsb' Functions.pagesize_bits m.vpnBits (BitVec.extractLsb' 0 m.width va)) = m.vpnOf va := by
  rw [BitVec.setWidth_eq]
  exact BitVec.extractLsb'_extractLsb'_of_le (by cases m <;> decide)

theorem PagingMode.get_root_level_eq (m : PagingMode) : get_root_level m.width = m.rootLevel := by
  cases m <;> rfl

end MachCSL
