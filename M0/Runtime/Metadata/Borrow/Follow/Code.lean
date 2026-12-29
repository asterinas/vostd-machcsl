import M0.Runtime.Metadata.Borrow.Descend.Code

/-! Valid parent pointers take a different inlined search path. The
final test examines only the low byte and branches to the leaf call
when the destination has no valid translation. -/
namespace M0.Runtime.Metadata.Borrow.Follow
open MachCSL M0.Early
open Reserve (Level)

def entry : Level → PAddr
  | .root => Lookup.hitPC
  | .middle => Install.exitPC .root + 24
  | .last => Install.exitPC .middle + 24

def present : Level → PAddr
  | .root => entry .middle
  | .middle => entry .last
  | .last => entry .last + 34

def dest (l : Level) (pte : PAddr) :=
  if pte &&& 1 != 0 then present l else Descend.exitPC l

def snapshot : Binary.Snapshot :=
  [⟨(entry .root).toNat,40,0xb503ee059ee300157593000d35039d2201b57d3301b95513945e8c696466050a2205906300e57593⟩,
   ⟨(entry .middle).toNat,40,0xb5031e059d6300157593000d35039d2201b57d3301295513945e8c696466050a3005916300e57593⟩,
   ⟨(entry .last).toNat,36,0x5517c60503e3890500044503942a01b5753300995513945e8c696466050ae1fd00e57593⟩]

def sites : Level → List Site
  | .root => rv_sites% snapshot [entry .root,Descend.exitPC .root]
  | .middle => rv_sites% snapshot [entry .middle,Descend.exitPC .middle]
  | .last => rv_sites% snapshot [entry .last,present .last]

def rowsAt (l : Level) := Early.code (sites l)
def rows := rowsAt .root ++ rowsAt .middle ++ rowsAt .last

theorem size : rows.length = 36 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Metadata.Borrow.Follow
