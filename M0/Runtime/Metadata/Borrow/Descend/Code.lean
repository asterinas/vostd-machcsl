import M0.Runtime.Metadata.Borrow.Install.Code

/-! After installing an empty table, load the next entry and branch to
the next allocation site or the leaf constructor. The compiler uses LD
for intermediate entries and LBU for the leaf validity test. -/
namespace M0.Runtime.Metadata.Borrow.Descend
open MachCSL M0.Early
open Reserve (Level)

def exitPC : Level → PAddr
  | .root => Reserve.request .middle
  | .middle => Reserve.request .last
  | .last => Install.exitPC .last + 22

def snapshot : Binary.Snapshot :=
  [⟨(Install.exitPC .root).toNat,24,0x1005866300157593000d35039d2201b57d3301b955136dc6⟩,
   ⟨(Install.exitPC .middle).toNat,24,0xe00587e300157593000d35039d2201b57d33012955136dc6⟩,
   ⟨(Install.exitPC .last).toNat,22,0x3a051163890500044503942a01b57533009955136dc6⟩]

def sites : Level → List Site
  | .root => rv_sites% snapshot [Install.exitPC .root,Install.exitPC .root+24]
  | .middle => rv_sites% snapshot [Install.exitPC .middle,Install.exitPC .middle+24]
  | .last => rv_sites% snapshot [Install.exitPC .last,exitPC .last]

def rowsAt (l : Level) := Early.code (sites l)

theorem size (l : Level) : (rowsAt l).length = 7 ∧ ((rowsAt l).map Prod.fst).Nodup := by
  cases l <;> decide +kernel

end M0.Runtime.Metadata.Borrow.Descend
