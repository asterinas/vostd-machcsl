import M0.Runtime.Metadata.Borrow.Pack.Code

/-! All three calls use the same encoder. Each call site has a separate
store into the parent table, outside the ordinary stack spans. -/
namespace M0.Runtime.Metadata.Borrow.Install
open MachCSL M0.Early
open Reserve (Level)
open Pack (storePC nextPC)

def exitPC (l : Level) := nextPC l

def store : Level → List Site
  | .root => rv_sites% Pack.snapshot [storePC .root,nextPC .root]
  | .middle => rv_sites% Pack.snapshot [storePC .middle,nextPC .middle]
  | .last => rv_sites% Pack.snapshot [storePC .last,nextPC .last]

def rowsAt (l : Level) := Pack.rowsAt l ++ Encode.rows ++ Early.code (store l)
def rows := rowsAt .root

theorem size (l : Level) : (rowsAt l).length = 33 ∧ ((rowsAt l).map Prod.fst).Nodup := by
  cases l <;> decide +kernel

end M0.Runtime.Metadata.Borrow.Install
