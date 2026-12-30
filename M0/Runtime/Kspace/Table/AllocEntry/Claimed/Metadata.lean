import M0.Runtime.Kspace.Table.AllocEntry.Claimed.Spec

/-! Byte layout of a new table descriptor. The level decrement is
performed in RV64 and then truncated by ZEXT.B. Stores publish the
child count, level and unused lock byte in little-endian order. -/
namespace M0.Runtime.Kspace.Table.AllocEntry.Claimed
open MachCSL M0.Early

set_option maxRecDepth 65536
set_option maxHeartbeats 1500000

theorem decrement : ∀ l : BitVec 8,
    (l.setWidth 64 + (-1)) &&& 255 = (l-1).setWidth 64 := by decide +kernel

theorem dataStore : ∀ l : BitVec 8, Store.sw.value (metadata l) = data l := by
  change ∀ l : BitVec 8, (metadata l).extractLsb' 0 32 = data l
  decide +kernel

theorem flagsStore : ∀ l : BitVec 8, Store.sh.value (metadata l >>> 32) = 0 := by decide +kernel

theorem levelByte : ∀ l : BitVec 8, nthByte (n := 4) (data l) 3 = l-1 := by decide +kernel

end M0.Runtime.Kspace.Table.AllocEntry.Claimed
