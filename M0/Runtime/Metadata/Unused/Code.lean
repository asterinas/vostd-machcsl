import M0.Code.Advance
import M0.Code.MetadataImage
import M0.Runtime.Metadata.Claim.Relocate
import M0.Runtime.Metadata.SegmentFields
import M0.Runtime.Metadata.Scan.Code

/-! Segment::from_unused accepts a nonempty aligned interval below
the published upper bound. Its first frame must also pass both tracked
endpoint checks before LR.D.AQ. -/
namespace M0.Runtime.Metadata.Unused
open MachCSL M0.Early M0.Bare

def alignPCAt (q : SegmentKind) := q.relocate (rv_pc% KA.segmentEarly [19])
def checkedPCAt (q : SegmentKind) := q.relocate (rv_pc% KA.segmentEarly [41])
def preparePCAt (q : SegmentKind) := q.relocate (rv_pc% KA.segmentEarly [48])

def entry := Claim.fromUnused
def alignPC := alignPCAt .early
def checkedPC := checkedPCAt .early
def preparePC := preparePCAt .early

def push := rv_sites% KA.metadataSnapshot [entry,rv_next% entry [14]]
def align := rv_sites% KA.metadataSnapshot [rv_next% entry [14],rv_next% entry [17]]
def validate := rv_sites% KA.metadataSnapshot [alignPC,rv_pc% KA.segmentEarly [22]]
def range := rv_sites% KA.metadataSnapshot [checkedPC,rv_pc% KA.segmentEarly [46]]
def prepare := rv_sites% KA.metadataSnapshot [preparePC,Claim.entry .first]
def pushAt (q : SegmentKind) := q.atKind push
def alignAt (q : SegmentKind) := q.atKind align
def validateAt (q : SegmentKind) := q.patch (q.atKind validate)
def rangeAt (q : SegmentKind) := q.atKind range
def prepareAt (q : SegmentKind) := q.patch (q.atKind prepare)

def sitesAt (q : SegmentKind) := pushAt q ++ alignAt q ++ validateAt q ++ rangeAt q ++ prepareAt q
def rowsAt (q : SegmentKind) := Early.code (sitesAt q)
def sites := sitesAt .early
def rows := rowsAt .early

theorem sizeAt (q : SegmentKind) : (rowsAt q).length = 36 ∧ ((rowsAt q).map Prod.fst).Nodup := by
  cases q <;> decide +kernel

theorem size : rows.length = 36 ∧ (rows.map Prod.fst).Nodup := sizeAt .early

end M0.Runtime.Metadata.Unused
