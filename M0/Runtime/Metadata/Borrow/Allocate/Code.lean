import M0.Runtime.Metadata.Borrow.Commit.Code

namespace M0.Runtime.Metadata.Borrow.Allocate
open Reserve (Level)

def rowsAt (l : Level) := Choose.rowsAt l ++ Commit.rowsAt l
def rows := rowsAt .root

theorem size (l : Level) :
    (rowsAt l).length = (if l = .root then 37 else 38) ∧ ((rowsAt l).map Prod.fst).Nodup := by
  cases l <;> decide +kernel

end M0.Runtime.Metadata.Borrow.Allocate
