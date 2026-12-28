import M0.Runtime.Pools
import M0.Memory.Regions.Normalize.Merge

/-! The RAM bank and four physical endpoints read by early_alloc.
The allocator itself has no dependency on a DTB or processor count.
The bound is used for the low cursor addition in sequences of calls. -/
namespace M0.Runtime.Pools
open MachCSL M0.Regions.Normalize

structure Arena where
  ram : RamBank
  lowBase : PAddr
  lowLimit : PAddr
  highBase : PAddr
  highLimit : PAddr
  below : lowLimit.toNat ≤ 2^32

def Arena.ofBoot (b : BootConfig) : Arena where
  ram := b.ram
  lowBase := (layoutFor b).main.start
  lowLimit := lowEnd (layoutFor b)
  highBase := highStart (layoutFor b)
  highLimit := highEnd (layoutFor b)
  below := by rw [lowEnd_eq]; exact Nat.min_le_right ..

instance : Coe BootConfig Arena := ⟨Arena.ofBoot⟩

end M0.Runtime.Pools
