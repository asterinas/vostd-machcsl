import M0.Runtime.Metadata.SegmentKind

/-! Both LR/SC loops have the same relative branch displacements in
all constructors. The caller checks the relocated rows against the
ELF for every constructor it can enter. -/
namespace M0.Runtime.Metadata.Claim
open MachCSL M0.Bare M0.Mapped

def entryAt (q : SegmentKind) (k : Kind) : PAddr := q.base + (entry k - fromUnused)

def exitPCAt (q : SegmentKind) (k : Kind) : PAddr :=
  entryAt q k + if k = .first then 16 else 14

def rowsAt (q : SegmentKind) (k : Kind) : Switch.Code :=
  (rows k).map fun row => (q.base + (row.1 - fromUnused),row.2)

end M0.Runtime.Metadata.Claim
