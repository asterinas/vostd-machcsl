import M0.Code.MetadataImage
import M0.Runtime.Metadata.Claim.Code
import M0.Runtime.Metadata.Unused.Code

/-! Both constructor copies claim the reference word, initialize the
vtable, then publish a reference count of one after the release fence. -/
namespace M0.Runtime.Metadata.Fill
open MachCSL M0.Early M0.Bare
open Claim (Kind)

def dataPCAt (q : SegmentKind) : Kind → PAddr
  | .first => Claim.exitPCAt q .first + 14
  | .next => Claim.exitPCAt q .next

def exitPCAt (q : SegmentKind) (k : Kind) := dataPCAt q k + 12

abbrev firstPC := Claim.exitPCAt .early .first
abbrev againPC := Claim.exitPCAt .early .next
abbrev dataPC := dataPCAt .early
abbrev exitPC := exitPCAt .early

def baseReg : Kind → Reg
  | .first => 5
  | .next => 29

def prepare : Kind → List Site
  | .first => rv_sites% KA.metadataSnapshot [firstPC,dataPC .first]
  | .next => []

def table : Kind → Row
  | .first => rv_row% KA.metadataSnapshot [dataPC .first]
  | .next => rv_row% KA.metadataSnapshot [dataPC .next]

def fence : Kind → List Site
  | .first => rv_sites% KA.metadataSnapshot [(rv_pc% KA.segmentEarly [68]),(rv_pc% KA.segmentEarly [69])]
  | .next => rv_sites% KA.metadataSnapshot [(rv_pc% KA.segmentEarly [102]),(rv_pc% KA.segmentEarly [103])]

def publish : Kind → Row
  | .first => rv_row% KA.metadataSnapshot [(rv_pc% KA.segmentEarly [69])]
  | .next => rv_row% KA.metadataSnapshot [(rv_pc% KA.segmentEarly [103])]

def prepareAt (q : SegmentKind) : Kind → List Site
  | .first => q.patch (q.atKind (prepare .first))
  | .next => []

def fenceAt (q : SegmentKind) : Kind → List Site
  | .first => q.atKind (fence .first)
  | .next => q.atKind (fence .next)

def storesAt (q : SegmentKind) (k : Kind) := [(dataPCAt q k,table k)] ++
  Early.code (fenceAt q k) ++ [(dataPCAt q k+8,publish k)]

def rowsAt (q : SegmentKind) (k : Kind) :=
  Claim.rowsAt q k ++ Early.code (prepareAt q k) ++ storesAt q k

def rows := rowsAt .early

theorem sizeAt (q : SegmentKind) (k : Kind) :
    (rowsAt q k).length = (if k = .first then 11 else 7) ∧
      ((rowsAt q k).map Prod.fst).Nodup := by
  cases k <;> cases q <;> decide +kernel

theorem size (k : Kind) :
    (rows k).length = (if k = .first then 11 else 7) ∧ ((rows k).map Prod.fst).Nodup :=
  sizeAt .early k

end M0.Runtime.Metadata.Fill
