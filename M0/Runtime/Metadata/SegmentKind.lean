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

def vtable : SegmentKind → PAddr
  | .kernel => rv_addr% KA.metadataSnapshot [base .kernel + 166, base .kernel + 172]
  | .metaPage => rv_addr% KA.metadataSnapshot [base .metaPage + 166, base .metaPage + 172]
  | .reserved => rv_addr% KA.metadataSnapshot [base .reserved + 166, base .reserved + 172]
  | .unusable => rv_addr% KA.metadataSnapshot [base .unusable + 166, base .unusable + 172]
  | .early => rv_addr% KA.metadataSnapshot [base .early + 166, base .early + 172]

end SegmentKind
end M0.Runtime.Metadata
