import M0.Runtime.Metadata.Fill.Code
import M0.Runtime.Metadata.ReturnSegment.Code

/-! A successful segment constructor. The body is repeated once per
additional frame. The first and repeated compare-exchanges have their
own ELF sites and share the same descriptor publication protocol. -/
namespace M0.Runtime.Metadata.Construct
open MachCSL M0.Early

def startPCAt (q : SegmentKind) := Fill.exitPCAt q .first
def morePCAt (q : SegmentKind) := startPCAt q + 46
def loopPCAt (q : SegmentKind) := startPCAt q + 56
def advancePCAt (q : SegmentKind) := Fill.exitPCAt q .next
def leavePCAt (q : SegmentKind) := advancePCAt q + 14

abbrev startPC := startPCAt .early
abbrev morePC := morePCAt .early
abbrev loopPC := loopPCAt .early
abbrev advancePC := advancePCAt .early
abbrev leavePC := leavePCAt .early

def window : Binary.Snapshot :=
  [⟨startPC.toNat,88,0xbf2f028e8f939ea600635e9307e37763d2673f0307e36b634e918e76ce67bf0355fd9eae6e89005583330603866301c3063399f6e076fff6039300598333961a02729e1362850062999300c3531300c036338e7540b60333⟩,
   ⟨advancePC.toNat,18,0x55f9a829fa039fe38672005e0eb313fd9316⟩]

def count := rv_sites% window [startPC,morePC]
def more := rv_sites% window [morePC,loopPC]
def visit := rv_sites% window [loopPC,Claim.entry .next]
def advance := rv_sites% window [advancePC,leavePC]
def leave := rv_sites% window [leavePC,leavePC+2]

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
