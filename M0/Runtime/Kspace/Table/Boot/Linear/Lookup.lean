import M0.Runtime.Kspace.Table.Boot.Linear.Geometry
import M0.Boot.Paging.MappedAddr

/-! Relate the child bytes to Sail's PPN decoder and the Sv48
superpage address calculation. The offset is an arbitrary byte in
the installed prefix, including bytes beyond the first 4 KiB page. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap

set_option maxRecDepth 65536
set_option maxHeartbeats 600000

variable {b : BootConfig} {s t u v : State} {a word : PAddr} {i j : Nat}

open LeanRV64D.Functions (PPN_of_PTE)

theorem ppn (pte : PAddr) :
    PPN_of_PTE pte = BitVec.extractLsb' 12 44 ((pte <<< 2) &&& Borrow.Setup.ppnMask) := by
  rw [BitVec.extractLsb'_and,show BitVec.extractLsb' 12 44 Borrow.Setup.ppnMask =
    BitVec.allOnes 44 by decide +kernel,BitVec.and_allOnes]
  change BitVec.extractLsb' 10 44 pte = _
  ext k hk
  rw [BitVec.getElem_extractLsb',BitVec.getElem_extractLsb',
    BitVec.getLsbD_shiftLeft,show 12+k-2 = 10+k by omega]
  simp [show ¬12+k < 2 by omega,show 12+k < 64 by omega]

def entryAt (page : Bytes) (va : PAddr) (level : Nat) :=
  Table.Enter.selected page (vpnIdx (PagingMode.sv48.vpnOf va) level).toNat

private theorem within (n : Nat) (hi : n < 2^39) :
    ((0xffff800000000000 + n) / 2^12 % 2^36) / 2^18 % 2^9 = n / 2^30 := by
  omega

private theorem base (n : Nat) (hi : n < 2^39) :
    ((n / 2^30 * 2^30 / 2^12) % 2^44) = n / 2^30 * 2^18 := by
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

private theorem combine (n : Nat) (hi : n < 2^39) :
    ((n / 2^30 * 2^18 / 2^18 % 2^26 * 2^18 +
        (0xffff800000000000 + n) / 2^12 % 2^36 % 2^18) % 2^44 * 2^12 +
      (0xffff800000000000 + n) % 2^12) % 2^64 = n := by
  rw [Nat.mul_div_cancel _ (by decide : 0 < 2^18), Nat.mod_eq_of_lt (by omega : n / 2^30 < 2^26)]
  rw [Nat.mod_mod_of_dvd _ (by decide : 2^18 ∣ 2^36)]
  omega

theorem direct_at {pa : PAddr} (lo : pa.toNat < 2^39) :
    (direct pa).toNat = 0xffff800000000000 + pa.toNat := by
  change (0xffff800000000000 + pa.toNat) % 2^64 = _
  exact Nat.mod_eq_of_lt (by omega)

theorem vpnNat (low : a.toNat < 2^39) :
    (PagingMode.sv48.vpnOf (direct a)).toNat = 2^35 + a.toNat / 2^12 := by
  simp only [PagingMode.vpnOf,BitVec.extractLsb'_toNat,direct_at low,Nat.shiftRight_eq_div_pow,
    show PagingMode.sv48.vpnBits = 36 by rfl]
  omega

theorem vpnAt (low : a.toNat < 2^39) :
    PagingMode.sv48.canonical (direct a) ∧
      vpnIdx (PagingMode.sv48.vpnOf (direct a)) 3 = 256 ∧
      (vpnIdx (PagingMode.sv48.vpnOf (direct a)) 2).toNat = a.toNat / 2^30 := by
  have addr := direct_at low
  have geo := M0.Mapped.linearGeometry (direct a) (by omega) (by omega)
  refine ⟨geo.1,?_,?_⟩
  · rw [←geo.2.1 3 (by decide) (by decide)]
    decide +kernel
  simp only [vpnIdx,PagingMode.vpnOf,BitVec.extractLsb'_toNat,addr,
    Nat.shiftRight_eq_div_pow,show PagingMode.sv48.vpnBits = 36 by rfl]
  exact within _ low

private theorem offsetPpn (low : a.toNat < 2^39) :
    (BitVec.extractLsb' 12 44 (offset (a.toNat / 2^30))).toNat =
      a.toNat / 2^30 * 2^18 := by
  have align : (offset (a.toNat / 2^30)).toNat = a.toNat / 2^30 * 2^30 := by
    rw [offset,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.extractLsb'_toNat,align,Nat.shiftRight_eq_div_pow]
  exact base _ low

private theorem alignedPpn (low : a.toNat < 2^39) :
    pageAligned 2 (BitVec.extractLsb' 12 44 (offset (a.toNat / 2^30))) := by
  unfold pageAligned
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat,offsetPpn low,Nat.shiftRight_zero]
  exact Nat.mul_mod_left _ _

private theorem translated (low : a.toNat < 2^39) :
    paOf (pagePpn 2 (BitVec.extractLsb' 12 44 (offset (a.toNat / 2^30)))
      (PagingMode.sv48.vpnOf (direct a))) (direct a) = a := by
  apply BitVec.eq_of_toNat_eq
  unfold paOf pagePpn PagingMode.vpnOf
  rw [BitVec.toNat_setWidth,BitVec.toNat_append_eq_mul_add,BitVec.toNat_setWidth,
    BitVec.toNat_append_eq_mul_add,BitVec.extractLsb'_toNat,offsetPpn low]
  simp only [BitVec.extractLsb'_toNat,direct_at low,show PagingMode.sv48.vpnBits = 36 by rfl,
    Nat.shiftRight_eq_div_pow,Nat.pow_zero,Nat.div_one]
  exact combine _ low

theorem lookup (page : Bytes) (small : Cursor.wide b.limit = false)
    (covered : a.toNat < count b * 2^30)
    (decoded : ((Table.Enter.selected page (a.toNat / 2^30) <<< 2) &&& Borrow.Setup.ppnMask) =
      offset (a.toNat / 2^30)) :
    let va := direct a
    let vpn := PagingMode.sv48.vpnOf va
    let pte := entryAt page va 2
    PagingMode.sv48.canonical va ∧ vpnIdx vpn 3 = 256 ∧
      (vpnIdx vpn 2).toNat = a.toNat / 2^30 ∧
      pageAligned 2 (PPN_of_PTE pte) ∧
      paOf (pagePpn 2 (PPN_of_PTE pte) vpn) va = a := by
  have low : a.toNat < 2^39 := by
    clear decoded
    have := count_lt small
    omega
  obtain ⟨canon,top,idx⟩ := vpnAt low
  dsimp only [entryAt]
  rw [idx,ppn,decoded]
  exact ⟨canon,top,rfl,alignedPpn low,translated low⟩

end M0.Runtime.Kspace.Table.Boot.Linear
