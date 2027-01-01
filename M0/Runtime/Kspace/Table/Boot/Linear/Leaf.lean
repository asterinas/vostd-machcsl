import M0.Runtime.Kspace.Table.Boot.Linear.Spec

/-! Decode the actual entries written to the direct-map child. The
accessed and dirty flags depend on the saved ISA extension word.
A completed prefix leaves every subsequent slot empty. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

variable {a : PAddr} {b : BootConfig} {i j : Nat}

/-- The leaf and pointer forms carry the same PPN. Their low tag bits
disappear when the caller shifts the entry into a physical address. -/
theorem decodePage (fit : Borrow.Encode.Fits a) (ext : BitVec 8) (exec : Bool := false) :
    ((PageEntry.value a ext exec <<< 2) &&& Borrow.Setup.ppnMask) = a ∧
    (PageEntry.value a ext exec &&& 1023) = PageEntry.bits (PageEntry.enabled ext) exec := by
  have clear (k : PAddr) (mask : Borrow.Encode.addressMask &&& k = 0#64) :
      Borrow.Encode.pageBits a &&& k = 0#64 := by
    rw [Borrow.Encode.pageBits,BitVec.and_assoc,mask,BitVec.and_zero]
  have ptr := fit.decode
  rw [Borrow.Encode.encoded,show Borrow.Encode.flagBits 0 = 0#64 by decide +kernel,
    BitVec.zero_or,BitVec.add_eq_or_of_and_eq_zero _ _ (clear 1 (by decide +kernel)),
    BitVec.shiftLeft_or_distrib,BitVec.and_or_distrib_right,
    show ((1 : PAddr) <<< 2) &&& Borrow.Setup.ppnMask = 0#64 by decide +kernel,
    BitVec.or_zero] at ptr
  unfold PageEntry.value
  constructor
  · rw [BitVec.shiftLeft_or_distrib,BitVec.and_or_distrib_right,ptr,
      show (PageEntry.bits (PageEntry.enabled ext) exec <<< 2) &&& Borrow.Setup.ppnMask = 0#64 by
        cases PageEntry.enabled ext <;> cases exec <;> decide +kernel,BitVec.or_zero]
  rw [BitVec.and_or_distrib_right,clear 1023 (by decide +kernel),BitVec.zero_or]
  cases PageEntry.enabled ext <;> cases exec <;> decide +kernel

theorem leaf (word : PAddr) (small : Cursor.wide b.limit = false) (hi : j < count b) :
    ((Table.Enter.selected (table word (count b)) j <<< 2) &&& Borrow.Setup.ppnMask) = offset j ∧
    (Table.Enter.selected (table word (count b)) j &&& 1023) =
      if PageEntry.enabled (Leaf.byte word) then 0xe7 else 0x27 := by
  rw [slot,ite_eq_left hi]
  exact decodePage (fits small (Nat.le_of_lt hi)) (Leaf.byte word)

theorem unused (word : PAddr) (hi : count b ≤ j) :
    Table.Enter.selected (table word (count b)) j = 0 := by
  rw [slot,ite_eq_right (Nat.not_lt_of_le hi)]

end M0.Runtime.Kspace.Table.Boot.Linear
