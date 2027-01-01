import M0.Runtime.Kspace.Table.Boot.Install.Series.Stride
import M0.Runtime.Kspace.Table.Boot.Linear.Leaf
import M0.Runtime.Kspace.Table.Boot.Linear.Lookup

/-! Read back installed entries for either mapper, including runs that start in the middle of a table. -/
namespace M0.Runtime.Kspace.Table.Boot.Install.Series
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open DirectMap
open LeanRV64D.Functions (PPN_of_PTE)
set_option maxHeartbeats 1800000
set_option maxRecDepth 65536

variable {q : Request} {i j : Nat} {va : PAddr}

theorem Valid.decode (ok : Valid q) (lt : i < j) (hi : j ≤ q.steps) :
    let pte := Table.Enter.selected (q.table j) (q.first + i)
    (pte <<< 2) &&& Borrow.Setup.ppnMask = q.target i ∧
      pte &&& 1023 = PageEntry.bits (PageEntry.enabled (Borrow.Leaf.byte q.word)) q.exec := by
  dsimp only
  rw [slotValue,ite_eq_left (by omega),Nat.add_sub_cancel_left]
  exact Linear.decodePage (ok.span.encodes ok.top (Nat.lt_of_lt_of_le lt hi)) _ _

/-- At a base-page leaf, any byte inside the installed prefix translates by
the same displacement from the physical base, independent of the lock level. -/
theorem Valid.resolveBase (ok : Valid q) (base : q.page = .base) (hi : j ≤ q.steps)
    (lo : q.va.toNat ≤ va.toNat) (bound : va.toNat < q.va.toNat + j * 4096) :
    let pte := Linear.entryAt (q.table j) va 0
    pageAligned 0 (PPN_of_PTE pte) ∧
    (paOf (pagePpn 0 (PPN_of_PTE pte) (PagingMode.sv48.vpnOf va)) va).toNat =
      q.pa.toNat + (va.toNat - q.va.toNat) ∧
    pte &&& 1023 = PageEntry.bits (PageEntry.enabled (Borrow.Leaf.byte q.word)) q.exec := by
  let i := (va.toNat - q.va.toNat) / 4096
  have lt : i < j := by unfold i; omega
  have within := Nat.lt_of_lt_of_le lt hi
  have width : q.page.width = 4096 := by rw [base]; rfl
  obtain ⟨_,paAlign,vaAlign⟩ := Page.fits_iff.mp ok.span.fit
  rw [width] at paAlign vaAlign
  have idx : (vpnIdx (PagingMode.sv48.vpnOf va) 0).toNat = q.first + i := by
    have room : q.first + i < 512 := (ok.span.inside within).2
    simp only [Request.first,start,width,i] at room
    simp only [vpnIdx,PagingMode.vpnOf,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow,
      show PagingMode.sv48.vpnBits = 36 by rfl,Request.first,start,width,i]
    omega
  obtain ⟨addr,flags⟩ := ok.decode lt hi
  dsimp only
  rw [Linear.entryAt,idx]
  refine ⟨?_,?_,flags⟩
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.extractLsb'_toNat]
    exact Nat.mod_one _
  have target : (q.target i).toNat = q.pa.toNat + i * 4096 := by
    rw [Request.target,(ok.span.addrs (Nat.le_of_lt within)).1,width]
  have top := (ok.span.encodes ok.top within).top
  change (q.target i).toNat < 2^54 at top
  rw [target] at top
  rw [Linear.ppn,addr]
  unfold paOf pagePpn
  rw [BitVec.toNat_setWidth,BitVec.toNat_append_eq_mul_add,BitVec.toNat_setWidth,
    BitVec.toNat_append_eq_mul_add]
  simp only [BitVec.extractLsb'_toNat,target,Nat.shiftRight_eq_div_pow,
    Nat.pow_zero,Nat.div_one,Nat.mul_zero,Nat.mod_one]
  unfold i at *
  omega

end M0.Runtime.Kspace.Table.Boot.Install.Series
