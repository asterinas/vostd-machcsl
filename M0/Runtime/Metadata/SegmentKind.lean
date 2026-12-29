import M0.Layout.DecodedAddress
import M0.Runtime.Metadata.Claim.Code

/-! The five segment constructors used by early frame metadata
initialization share the instruction layout. Their AUIPC references
to the tracking interval and vtable have different displacements. -/
namespace M0.Runtime.Metadata
open MachCSL

inductive SegmentKind where
  | kernel
  | metaPage
  | reserved
  | unusable
  | early
  deriving DecidableEq

namespace SegmentKind

def base : SegmentKind → PAddr
  | .kernel => KA.segmentKernel
  | .metaPage => KA.segmentPage
  | .reserved => KA.segmentReserved
  | .unusable => KA.segmentUnusable
  | .early => Claim.fromUnused

/-- The shared rows are relocated from the early constructor. Offsets are
measured from its instruction boundaries. The link proof checks the
resulting bytes separately for every concrete constructor. -/
def relocate (k : SegmentKind) (pc : PAddr) := k.base + (pc - Claim.fromUnused)

def vtable : SegmentKind → PAddr
  | .kernel => rv_addr% KA.metadataSnapshot [(rv_pc% KA.segmentKernel [63]), (rv_pc% KA.segmentKernel [65])]
  | .metaPage => rv_addr% KA.metadataSnapshot [(rv_pc% KA.segmentPage [63]), (rv_pc% KA.segmentPage [65])]
  | .reserved => rv_addr% KA.metadataSnapshot [(rv_pc% KA.segmentReserved [63]), (rv_pc% KA.segmentReserved [65])]
  | .unusable => rv_addr% KA.metadataSnapshot [(rv_pc% KA.segmentUnusable [63]), (rv_pc% KA.segmentUnusable [65])]
  | .early => rv_addr% KA.metadataSnapshot [(rv_pc% KA.segmentEarly [63]), (rv_pc% KA.segmentEarly [65])]

end SegmentKind
end M0.Runtime.Metadata
