import M0.Runtime.Metadata.Borrow.Tree.Encoding
import Batteries.Tactic.OpenPrivate

/-! Connect the mapper's byte arithmetic with the VPN decomposition
and address concatenation used by the Sv48 hardware walk. All offsets
in a descriptor page use the same walk. -/
namespace M0.Runtime.Metadata.Borrow.Tree
open MachCSL Allocation Captured
open private M0.Mapped.canonicalHigh from M0.Boot.Paging.MappedAddr

abbrev vpn (va : PAddr) := PagingMode.sv48.vpnOf va

variable {b : BootConfig} {i a : PAddr} {k : Nat}

theorem pteWord (page : Page b a) (j : BitVec 9) :
    pteAddr (ppn a) j = wordAt a j.toNat := by
  have bound := page.top
  have aligned := page.aligned
  have hi := j.isLt
  apply BitVec.eq_of_toNat_eq
  change (BitVec.setWidth 64 (ppn a ++ (j ++ 0#3))).toNat = _
  rw [page.dstWord (by omega),BitVec.toNat_setWidth,BitVec.toNat_append_eq_mul_add,
    BitVec.toNat_append_eq_mul_add,ppn,BitVec.toNat_setWidth,BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow,show (0#3).toNat = 0 from rfl]
  omega

theorem wordOk [Board] (p : Plan b) (ram : b.ram.Within machine.ram)
    (page : Page b a) (hk : k < 512) : pteAddrOk (wordAt a k) := by
  have low := page.low
  have base := p.bottom
  have high := page.high
  have aligned := page.aligned
  have whereAt := page.dstWord (Nat.le_of_lt hk)
  exact ⟨ram.contains ⟨by omega,by omega⟩,by omega⟩

theorem vpnSlot (va : PAddr) {l : Nat} (hl : l ≤ 3) :
    (vpnIdx (vpn va) l).toNat = slotIndex va (l * 9 + 9) := by
  simp only [vpnIdx,vpn,PagingMode.vpnOf,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow,
    show PagingMode.sv48.vpnBits = 36 from rfl]
  have split : (2:Nat)^36 = 2^(l*9) * 2^(36-l*9) := by
    rw [← Nat.pow_add,show l*9+(36-l*9) = 36 by omega]
  rw [split,Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _
    (Nat.pow_dvd_pow 2 (show 9 ≤ 36-l*9 by omega)),Nat.div_div_eq_div_mul,
    ← Nat.pow_add,show 12+l*9 = l*9+9+3 by omega]
  rfl

structure Geometry (b : BootConfig) (i : PAddr) (k : Nat) : Prop where
  canonical : PagingMode.sv48.canonical (target b i + BitVec.ofNat 64 k)
  same : vpn (target b i + BitVec.ofNat 64 k) = vpn (target b i)
  root : vpnIdx (vpn (target b i)) 3 = 448
  top : (vpnIdx (vpn (target b i)) 2).toNat = index3 (target b i)
  middle : (vpnIdx (vpn (target b i)) 1).toNat = index2 (target b i)
  last : (vpnIdx (vpn (target b i)) 0).toNat = index1 (target b i)
  physical : paOf (ppn (pagePA b i)) (target b i + BitVec.ofNat 64 k) =
    pagePA b i + BitVec.ofNat 64 k

private theorem rootIndex (p : Plan b) (covered : Descriptor.covered b)
    (hi : i < Descriptor.pages b) : vpnIdx (vpn (target b i)) 3 = 448 := by
  apply BitVec.eq_of_toNat_eq
  rw [vpnSlot _ (by decide)]
  have root := pteOffset (target b i) 36
  have eq : (target b i >>> 36) &&& 4088 = 448 * 8 := rootOffset p covered hi
  rw [eq] at root
  change 448 * 8 = slotIndex (target b i) 36 * 8 at root
  exact (Nat.eq_of_mul_eq_mul_right (by decide) root).symm

private theorem samePage {va : PAddr} (aligned : va.toNat % 4096 = 0)
    (offset : (va + BitVec.ofNat 64 k).toNat = va.toNat + k)
    (hk : k < 4096) : vpn (va + BitVec.ofNat 64 k) = vpn va := by
  apply BitVec.eq_of_toNat_eq
  simp only [vpn,PagingMode.vpnOf,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow,offset]
  rw [show (va.toNat + k) / 2^12 = va.toNat / 2^12 by omega]

private theorem phys {va : PAddr} (page : Page b a) (aligned : va.toNat % 4096 = 0)
    (offset : (va + BitVec.ofNat 64 k).toNat = va.toNat + k) (hk : k < 4096) :
    paOf (ppn a) (va + BitVec.ofNat 64 k) = a + BitVec.ofNat 64 k := by
  have hi := page.top
  have lo := page.aligned
  apply BitVec.eq_of_toNat_eq
  rw [paOf,BitVec.toNat_setWidth,BitVec.toNat_append_eq_mul_add,ppn,
    BitVec.toNat_setWidth,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
    BitVec.extractLsb'_toNat,Nat.shiftRight_zero,offset,BitVec.toNat_add,BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show a.toNat / 2^12 < 2^44 by omega),
    Nat.mod_eq_of_lt (show k < 2^64 by omega),show (va.toNat + k) % 2^12 = k by omega,
    show a.toNat / 2^12 * 2^12 = a.toNat by omega]

theorem geometry (p : Plan b) (covered : Descriptor.covered b)
    (hi : i < Descriptor.pages b) (hk : k < 4096) : Geometry b i k := by
  have bound := pageBound p covered hi
  have addr := Captured.address p covered hi
  have offset : (target b i + BitVec.ofNat 64 k).toNat = (target b i).toNat + k := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  have aligned : (target b i).toNat % 4096 = 0 := by omega
  exact ⟨M0.Mapped.canonicalHigh _ (by omega),samePage aligned offset hk,
    rootIndex p covered hi,vpnSlot _ (by decide),vpnSlot _ (by decide),vpnSlot _ (by decide),
    phys (descriptorPage p covered hi) aligned offset hk⟩

end M0.Runtime.Metadata.Borrow.Tree
