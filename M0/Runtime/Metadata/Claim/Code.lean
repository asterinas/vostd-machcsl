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

def fromUnused : Addr := 0xffffffff802555e2

def entry : Kind → Addr
  | .first => fromUnused + 0x96
  | .next => fromUnused + 0x116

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

def window : Binary.Snapshot :=
  [⟨(entry .first).toNat,16,0xfe039ae3180333af0b1813631403382f⟩,
   ⟨(entry .next).toNat,16,0xb823f875180fb42f04bf1663140fbf2f⟩]

def lr : Kind → Row
  | .first => rv_row% window [entry .first]
  | .next => rv_row% window [entry .next]

def check : Kind → Row
  | .first => rv_row% window [entry .first+4]
  | .next => rv_row% window [entry .next+4]

def sc : Kind → Row
  | .first => rv_row% window [entry .first+8]
  | .next => rv_row% window [entry .next+8]

def back : Kind → Row
  | .first => rv_row% window [entry .first+12]
  | .next => rv_row% window [entry .next+12]

def body (k : Kind) : Switch.Code :=
  [(entry k,lr k),(entry k+4,check k),(entry k+8,sc k)]

def rows (k : Kind) : Switch.Code := body k ++ [(entry k+12,back k)]

end M0.Runtime.Metadata.Claim
