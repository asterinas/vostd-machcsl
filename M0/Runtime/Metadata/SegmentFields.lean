import M0.Code.MetadataImage
import M0.Runtime.Metadata.SegmentSites

/-! Each constructor has its own AUIPC pairs for the tracking interval
and the vtable. Reuse the early allocator for all other instructions. -/
namespace M0.Runtime.Metadata.SegmentKind
open MachCSL M0.Early

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

def limitImm (q : SegmentKind) := PcRel.lo12 (q.base + 40) KA.maxPaddr

def startImm (q : SegmentKind) := PcRel.lo12 (q.base + 112) KA.minPaddr

def fields : SegmentKind → List Site
  | .early => []
  | .kernel => rv_sites% KA.metadataSnapshot
      [base .kernel+40,base .kernel+48,
       base .kernel+112,base .kernel+120,
       base .kernel+126,base .kernel+130,
       base .kernel+166,base .kernel+170,
       base .kernel+172,base .kernel+176,
       base .kernel+248,base .kernel+252,
       base .kernel+260,base .kernel+264]
  | .metaPage => rv_sites% KA.metadataSnapshot
      [base .metaPage+40,base .metaPage+48,
       base .metaPage+112,base .metaPage+120,
       base .metaPage+126,base .metaPage+130,
       base .metaPage+166,base .metaPage+170,
       base .metaPage+172,base .metaPage+176,
       base .metaPage+248,base .metaPage+252,
       base .metaPage+260,base .metaPage+264]
  | .reserved => rv_sites% KA.metadataSnapshot
      [base .reserved+40,base .reserved+48,
       base .reserved+112,base .reserved+120,
       base .reserved+126,base .reserved+130,
       base .reserved+166,base .reserved+170,
       base .reserved+172,base .reserved+176,
       base .reserved+248,base .reserved+252,
       base .reserved+260,base .reserved+264]
  | .unusable => rv_sites% KA.metadataSnapshot
      [base .unusable+40,base .unusable+48,
       base .unusable+112,base .unusable+120,
       base .unusable+126,base .unusable+130,
       base .unusable+166,base .unusable+170,
       base .unusable+172,base .unusable+176,
       base .unusable+248,base .unusable+252,
       base .unusable+260,base .unusable+264]

def patch (q : SegmentKind) (xs : List Site) : List Site :=
  xs.map fun x => (q.fields.find? (fun alt => alt.pc == x.pc)).getD x

end M0.Runtime.Metadata.SegmentKind
