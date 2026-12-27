import M0.Memory.Regions.Geometry

/-! Physical ranges published by EarlyFrameAllocator::new on the
six-record path. Endpoints are exclusive. The earlier candidate
survives a tie, including the initial empty range at 0..0. -/

namespace M0.Runtime.Pools
open MachCSL M0.Regions.Normalize

def lowEnd (l : RegionLayout) : BitVec 64 :=
  BitVec.ofNat 64 (min l.dtbStart (2^32))

def middleBytes (l : RegionLayout) := l.dtbStart - 2^32
def lastBase (l : RegionLayout) := max l.dtbEnd (2^32)
def lastBytes (l : RegionLayout) := l.ram.limit - lastBase l

def highStart (l : RegionLayout) : BitVec 64 :=
  BitVec.ofNat 64 (if middleBytes l < lastBytes l then lastBase l
                  else if 2^32 < l.dtbStart then 2^32 else 0)

def highEnd (l : RegionLayout) : BitVec 64 :=
  BitVec.ofNat 64 (if middleBytes l < lastBytes l then l.ram.limit
                  else if 2^32 < l.dtbStart then l.dtbStart else 0)

theorem lowEnd_eq (l : RegionLayout) :
    (lowEnd l).toNat = min l.dtbStart (2^32) := by
  rw [lowEnd,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

end M0.Runtime.Pools
