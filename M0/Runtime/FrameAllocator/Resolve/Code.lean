import M0.Code.Advance
import M0.Code.AllocatorImage
import M0.Runtime.FrameAllocator.Add.Code
import M0.Code.Project

/-! Lookup of a metadata pointer from an aligned frame address.
The three traces distinguish a miss below the tracked range, a
miss at or above its limit, and a successful lookup. -/
namespace M0.Runtime.FrameAllocator.Resolve
open MachCSL M0.Early

def entry : PAddr := KA.getSlot
def testPC := rv_next% entry [7]
def upperPC := rv_next% entry [10]
def hitPC := rv_next% entry [13]
def missPC := rv_next% entry [20]
def align := rv_sites% KA.allocatorSnapshot [entry,rv_next% entry [2]]
def lower := rv_sites% KA.allocatorSnapshot [testPC,upperPC]
def upper := rv_sites% KA.allocatorSnapshot [upperPC,hitPC]
def success := rv_sites% KA.allocatorSnapshot [hitPC,missPC]
def error := rv_sites% KA.allocatorSnapshot [missPC,rv_next% entry [25]]
def common := align ++ lower
def sites (before after : Bool) :=
  common ++ if before then error else upper ++ if after then error else success
def rows := code (common ++ upper ++ success ++ error)

theorem size : rows.length = 20 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.FrameAllocator.Resolve
