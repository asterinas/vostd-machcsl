import M0.Runtime.Metadata.Borrow.Reserve.Code

/-! Both cursor checks are present at all three allocation sites. The
root version forms the cursor address before branching. The other two
choose that address after a successful branch. -/
namespace M0.Runtime.Metadata.Borrow.Choose
open MachCSL M0.Early
open Reserve (Level lowPC)

inductive Lane where
  | low
  | high
  deriving DecidableEq

def highPC : Level → PAddr
  | .root => lowPC .root + 28
  | .middle => lowPC .middle + 24
  | .last => lowPC .last + 24

def commitPC : Level → PAddr
  | .root => lowPC .root + 56
  | .middle => lowPC .middle + 58
  | .last => Capture.setupPC + 0xb8

def failurePC := Lookup.missPC + 0x36c

def snapshot : Binary.Snapshot :=
  [⟨(lowPC .root).toNat,58,0x767d2ac6f963038a85938ec995367686028ab60330a5e86375fd038ab50302c6e063030a85938ec995367686018ab60332a5e66375fd030ab503⟩,
   ⟨(lowPC .middle).toNat,60,0x767d030a8593a019038a85930ab670638e4995327606028ab58310a5e56375fd038ab50302b661638e4995327606018ab58312a5e16375fd030ab503⟩,
   ⟨(lowPC .last).toNat,56,0x7593b3bd038a859318b671638e4995327606028ab5831ea5ee6375fd038ab503d8b665e38e4995327606018ab58320a5ea6375fd030ab503⟩,
   ⟨(commitPC .last - 4).toNat,6,0x767d030a8593⟩]

def checks : Level → Lane → List Site
  | .root, .low => rv_sites% snapshot [lowPC .root,highPC .root]
  | .root, .high => rv_sites% snapshot [highPC .root,highPC .root+28]
  | .middle, .low => rv_sites% snapshot [lowPC .middle,highPC .middle]
  | .middle, .high => rv_sites% snapshot [highPC .middle,highPC .middle+24]
  | .last, .low => rv_sites% snapshot [lowPC .last,highPC .last]
  | .last, .high => rv_sites% snapshot [highPC .last,highPC .last+24]

def finish : Level → Lane → List Site
  | .root, _ => []
  | .middle, .low => rv_sites% snapshot [commitPC .middle-4,commitPC .middle]
  | .middle, .high => rv_sites% snapshot [highPC .middle+24,highPC .middle+30]
  | .last, .low => rv_sites% snapshot [commitPC .last-4,commitPC .last]
  | .last, .high => rv_sites% snapshot [highPC .last+24,highPC .last+30]

def rowsAt (l : Level) :=
  Early.code (checks l .low) ++ Early.code (checks l .high) ++
    Early.code (finish l .low) ++ Early.code (finish l .high)
def rows := rowsAt .root

theorem size (l : Level) :
    (rowsAt l).length = (if l = .root then 18 else 19) ∧ ((rowsAt l).map Prod.fst).Nodup := by
  cases l <;> decide +kernel

end M0.Runtime.Metadata.Borrow.Choose
