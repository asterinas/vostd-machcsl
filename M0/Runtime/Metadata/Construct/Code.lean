import M0.Code.MetadataImage
import M0.Runtime.Metadata.Fill.Code
import M0.Runtime.Metadata.ReturnSegment.Code

/-! A successful segment constructor. The body is repeated once per
additional frame. The first and repeated compare-exchanges have their
own ELF sites and share the same descriptor publication protocol. -/
namespace M0.Runtime.Metadata.Construct
open MachCSL M0.Early

def startPCAt (q : SegmentKind) := Fill.exitPCAt q .first
def morePCAt (q : SegmentKind) := q.relocate (rv_pc% KA.segmentEarly [84])
def loopPCAt (q : SegmentKind) := q.relocate (rv_pc% KA.segmentEarly [88])
def advancePCAt (q : SegmentKind) := Fill.exitPCAt q .next
def leavePCAt (q : SegmentKind) := q.relocate (rv_pc% KA.segmentEarly [109])

abbrev startPC := startPCAt .early
abbrev morePC := morePCAt .early
abbrev loopPC := loopPCAt .early
abbrev advancePC := advancePCAt .early
abbrev leavePC := leavePCAt .early

def count := rv_sites% KA.metadataSnapshot [startPC,morePC]
def more := rv_sites% KA.metadataSnapshot [morePC,loopPC]
def visit := rv_sites% KA.metadataSnapshot [loopPC,Claim.entry .next]
def advance := rv_sites% KA.metadataSnapshot [advancePC,leavePC]
def leave := rv_sites% KA.metadataSnapshot [leavePC,rv_pc% KA.segmentEarly [110]]

def countAt (q : SegmentKind) := q.atKind count
def moreAt (q : SegmentKind) := q.atKind more
def visitAt (q : SegmentKind) := q.patch (q.atKind visit)
def advanceAt (q : SegmentKind) := q.atKind advance
def leaveAt (q : SegmentKind) := q.atKind leave

def firstRows (q : SegmentKind) :=
  Unused.rowsAt q ++ Fill.rowsAt q .first ++ Early.code (countAt q)
def bodyRows (q : SegmentKind) :=
  Early.code (visitAt q) ++ Fill.rowsAt q .next ++ Early.code (advanceAt q)
def rowsAt (q : SegmentKind) :=
  firstRows q ++ Early.code (moreAt q) ++ bodyRows q ++ Early.code (leaveAt q) ++
    ReturnSegment.rowsAt q true
abbrev rows := rowsAt .early

theorem sizeAt (q : SegmentKind) :
    (rowsAt q).length = 107 ∧ ((rowsAt q).map Prod.fst).Nodup := by
  cases q <;> decide +kernel

theorem size : rows.length = 107 ∧ (rows.map Prod.fst).Nodup := sizeAt .early

end M0.Runtime.Metadata.Construct
