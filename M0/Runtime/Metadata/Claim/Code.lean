import M0.Code.Advance
import M0.Layout.PcRel
import M0.Code.MetadataImage
import MachCSL.Tactic.Code
import M0.Runtime.AtomicAccess

/-! The two inlined compare-exchange loops of
`Segment<EarlyAllocatedFrameMeta>::from_unused`. The second loop
has a compressed back edge. Both consume the same slot at offset 40. -/
namespace M0.Runtime.Metadata.Claim
open MachCSL M0.Bare M0.Mapped

inductive Kind where
  | first
  | next
  deriving DecidableEq

def fromUnused : Addr := KA.segmentEarly

def entry : Kind → Addr
  | .first => (rv_next% fromUnused [59])
  | .next => (rv_next% fromUnused [97])

def exitPC (k : Kind) := entry k + if k = .first then 16 else 14

def src : Kind → Reg
  | .first => 6
  | .next => 31

def expected : Kind → Reg
  | .first => 17
  | .next => 11

def old : Kind → Reg
  | .first => 16
  | .next => 30

def result : Kind → Reg
  | .first => 7
  | .next => 8

def lr : Kind → Row
  | .first => rv_row% KA.metadataSnapshot [entry .first]
  | .next => rv_row% KA.metadataSnapshot [entry .next]

def check : Kind → Row
  | .first => rv_row% KA.metadataSnapshot [(rv_pc% KA.segmentEarly [60])]
  | .next => rv_row% KA.metadataSnapshot [(rv_pc% KA.segmentEarly [98])]

def sc : Kind → Row
  | .first => rv_row% KA.metadataSnapshot [(rv_pc% KA.segmentEarly [61])]
  | .next => rv_row% KA.metadataSnapshot [(rv_pc% KA.segmentEarly [99])]

def back : Kind → Row
  | .first => rv_row% KA.metadataSnapshot [(rv_pc% KA.segmentEarly [62])]
  | .next => rv_row% KA.metadataSnapshot [(rv_pc% KA.segmentEarly [100])]

def body (k : Kind) : Switch.Code :=
  [(entry k,lr k),(entry k+4,check k),(entry k+8,sc k)]

def rows (k : Kind) : Switch.Code := body k ++ [(entry k+12,back k)]

end M0.Runtime.Metadata.Claim
