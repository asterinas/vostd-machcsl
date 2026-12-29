import M0.Runtime.Metadata.Claim.Relocate
import M0.Runtime.Metadata.SegmentFields
import M0.Runtime.Metadata.Scan.Code

/-! Segment::from_unused accepts a nonempty aligned interval below
the published upper bound. Its first frame must also pass both tracked
endpoint checks before LR.D.AQ. -/
namespace M0.Runtime.Metadata.Unused
open MachCSL M0.Early M0.Bare

def alignPCAt (q : SegmentKind) := q.base + 40
def checkedPCAt (q : SegmentKind) := q.base + 94
def preparePCAt (q : SegmentKind) := q.base + 112

def entry := Claim.fromUnused
def alignPC := alignPCAt .early
def checkedPC := checkedPCAt .early
def preparePC := preparePCAt .early

def window : Binary.Snapshot :=
  [⟨entry.toNat,38,0x4595c29916d200b666b3ec6ef06af466f862fc5ee0dae4d6e8d2eccef0caf4a6f8a2fc867119⟩,
   ⟨alignPC.toNat,14,0x459102c6f763d267368300037717⟩,
   ⟨checkedPC.toNat,16,0x4815c39900d5f7b316fd66851ac5fa63⟩,
   ⟨preparePC.toNat,40,0x382f0282831392a60065d29302d8949358fd0d15f763d26738830d15eb634811ce67b88300037797⟩]

def push := rv_sites% window [entry,entry+28]
def align := rv_sites% window [entry+28,entry+36]
def validate := rv_sites% window [alignPC,alignPC+12]
def range := rv_sites% window [checkedPC,checkedPC+14]
def prepare := rv_sites% window [preparePC,Claim.entry .first]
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
