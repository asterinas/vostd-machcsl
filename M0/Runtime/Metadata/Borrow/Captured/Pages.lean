import M0.Runtime.Metadata.Borrow.Captured.Index
import M0.Runtime.Metadata.Borrow.Index.Spec

/-! Every descriptor leaf maps its own page of the rounded allocation.
Even the last, partially used descriptor page fits in the direct map
when the last descriptor store does. -/
namespace M0.Runtime.Metadata.Borrow.Captured
open MachCSL Allocation FrameMeta M0.Regions.Normalize

set_option maxRecDepth 16384
set_option maxHeartbeats 900000

variable {b : BootConfig} {i j : PAddr}

theorem descriptorRegion (p : Plan b) :
    Descriptor.Region b (selectedCursor b).tail := by
  have above := Descriptor.above p
  rw [← p.table_eq] at above
  refine ⟨p.valid,?_,Nat.le_trans (Nat.le_of_lt p.bottom) above,?_⟩
  · unfold selectedCursor
    split
    · change (BitVec.ofNat 64 (metaStart b)).toNat % 4096 = 0
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt p.capacity.low (by decide))]
      exact p.dst_aligned _
    change (Pools.highStart (layoutFor b)).toNat % 4096 = 0
    rw [Pools.highStart,BitVec.toNat_ofNat]
    have aligned := p.layout.blobPage
    have bound := Nat.lt_trans p.layout.after p.layout.top
    unfold Pools.lastBase
    split
    · omega
    split <;> omega
  unfold selectedCursor
  split
  · rename_i low
    change (BitVec.ofNat 64 (metaStart b)).toNat + _ ≤ _
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt p.capacity.low (by decide))]
    exact Nat.le_trans low.dtb (Nat.le_of_lt p.top.1)
  rename_i high
  have room := p.capacity.2.resolve_left high
  have positive : 0 < bytesFor b.ram := Nat.mul_pos (countBounds p.valid).1 (by decide)
  have upper : (layoutFor b).dtbEnd < b.ram.limit := p.layout.after
  have top := p.top
  change (Pools.highStart (layoutFor b)).toNat + _ ≤ _
  rw [Pools.highStart,BitVec.toNat_ofNat]
  change (if b.dtbStart-2^32 < b.ram.limit - max (layoutFor b).dtbEnd (2^32) then
    max (layoutFor b).dtbEnd (2^32) else if 2^32 < b.dtbStart then 2^32 else 0) % 2^64 +
    bytesFor b.ram ≤ _
  change bytesFor b.ram ≤ max (b.dtbStart - 2^32)
    (b.ram.limit - max (layoutFor b).dtbEnd (2^32)) at room
  split
  · omega
  split <;> omega

def pagePA (b : BootConfig) (i : PAddr) := Index.delta i + (selectedCursor b).tail

theorem pageWithin (p : Plan b) (hi : i < Descriptor.pages b) :
    (pagePA b i).toNat = i.toNat * 4096 + (selectedCursor b).tail.toNat ∧
    (pagePA b i).toNat + 4096 ≤ (selectedCursor b).tail.toNat + bytesFor b.ram := by
  have upper := (descriptorRegion p).inside.2
  have top := p.valid.top
  change i.toNat < (Descriptor.pages b).toNat at hi
  rw [(Descriptor.sizes p.valid).2.2.1] at hi
  unfold bytesFor at *
  rw [pagePA,Index.delta,BitVec.toNat_add,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
  omega

theorem descriptorPage (p : Plan b) (map : Descriptor.covered b) (hi : i < Descriptor.pages b) :
    Page b (Index.delta i + (selectedCursor b).tail) := by
  change Page b (pagePA b i)
  obtain ⟨eq,upper⟩ := pageWithin p hi
  have low := Descriptor.above p
  rw [← p.table_eq] at low
  have region := descriptorRegion p
  have aligned := region.aligned
  refine ⟨by omega,Nat.le_trans upper region.inside.2,?_,by omega⟩
  unfold Descriptor.covered linearLimit at map
  unfold bytesFor pageCount at upper
  unfold linearLimit
  omega

theorem pageDistinct (p : Plan b) (hi : i < Descriptor.pages b)
    (hj : j < Descriptor.pages b) (ne : i ≠ j) : apart (pagePA b i) 4096 (pagePA b j) 4096 := by
  unfold apart
  rw [(pageWithin p hi).1,(pageWithin p hj).1]
  have diff : i.toNat ≠ j.toNat := fun eq => ne (BitVec.eq_of_toNat_eq eq)
  omega

end M0.Runtime.Metadata.Borrow.Captured
