import M0.Runtime.FrameAllocator.Add.Code
import M0.Code.Project

/-! Lookup of a metadata pointer from an aligned frame address.
The three traces distinguish a miss below the tracked range, a
miss at or above its limit, and a successful lookup. -/
namespace M0.Runtime.FrameAllocator.Resolve
open MachCSL M0.Early

def entry : PAddr := 0xffffffff8026bab8
def testPC := entry + 20
def upperPC := entry + 32
def hitPC := entry + 44
def missPC := entry + 60
def window : Binary.Snapshot :=
  [⟨entry.toNat,76,0x7175808200c50023460500b500a34591808200050023e50c95b616b6819956fd00c5fa63858636030002161702c5e06386c6360300021617808200c50023460500b500a34595ca0103459613⟩]

def align := rv_sites% window [entry,entry+6]
def lower := rv_sites% window [testPC,upperPC]
def upper := rv_sites% window [upperPC,hitPC]
def success := rv_sites% window [hitPC,missPC]
def error := rv_sites% window [missPC,entry+74]
def common := align ++ lower
def sites (before after : Bool) :=
  common ++ if before then error else upper ++ if after then error else success
def rows := code (common ++ upper ++ success ++ error)

theorem size : rows.length = 20 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.FrameAllocator.Resolve
