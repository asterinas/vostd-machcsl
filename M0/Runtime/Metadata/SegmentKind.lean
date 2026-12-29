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
  | .kernel => 0xffffffff80254d2a
  | .metaPage => 0xffffffff80254f58
  | .reserved => 0xffffffff80255186
  | .unusable => 0xffffffff802553b4
  | .early => Claim.fromUnused

def vtable : SegmentKind → PAddr
  | .kernel => 0xffffffff80280550
  | .metaPage => 0xffffffff80280580
  | .reserved => 0xffffffff802805b0
  | .unusable => 0xffffffff802805e0
  | .early => 0xffffffff80280610

end SegmentKind
end M0.Runtime.Metadata
