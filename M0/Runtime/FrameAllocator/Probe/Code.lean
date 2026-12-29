import M0.Code.Advance
import M0.Code.AllocatorImage
import M0.Runtime.FrameAllocator.Enlist.Code
import M0.Runtime.FrameAllocator.ListId.Code
import M0.Runtime.FrameAllocator.Resolve.Spec
import M0.Runtime.FrameAllocator.Buddy.Block

/-! A chunk of order 31 is already maximal. At smaller orders the
allocator probes the XOR buddy, whose address need not be tracked.
A successful lookup can allocate the list ID before the first push. -/
namespace M0.Runtime.FrameAllocator.Probe
open MachCSL M0.Early

def entry := Enlist.exitPC
def rankPC := rv_next% Insert.entry [234]
def locatePC := rv_next% entry [1]
def resumePC := rv_next% entry [10]
def ptrPC := rv_next% entry [12]
def readPC := rv_next% entry [13]
def checkPC := rv_next% entry [14]
def storePC := ListId.exitPC .probe
def exitPC := rv_next% Insert.entry [103]

def test := rv_sites% KA.allocatorSnapshot [entry,locatePC]
def rank := rv_sites% KA.allocatorSnapshot [rankPC,rv_next% rankPC [3]]
def selectPool := rv_sites% KA.allocatorSnapshot [rv_next% rankPC [3],rv_next% rankPC [6]]
def locate := rv_sites% KA.allocatorSnapshot [locatePC,resumePC]
def status := rv_sites% KA.allocatorSnapshot [resumePC,ptrPC]
def ptr := rv_sites% KA.allocatorSnapshot [ptrPC,readPC]
def tag := rv_row% KA.allocatorSnapshot [readPC]
def check := rv_sites% KA.allocatorSnapshot [checkPC,rv_next% entry [16]]
def store := rv_sites% KA.allocatorSnapshot [storePC,rv_next% ListId.probeEntry [9]]

def selectSites (k : Nat) := if k = 0 then test else test ++ rank ++ selectPool
def maximal := test ++ rank
def untilLookup (k : Nat) := selectSites k ++ locate
def lookup (b : BootConfig) (lo : PAddr) (k : Nat) :=
  untilLookup k ++ Resolve.trace b (Buddy.buddyAddr lo k) ++ status
def inspectRows := code ptr ++ [(readPC,tag)] ++ code check
def comparePC := rv_next% entry [16]
def allocate := ListId.rows .probe ++ code store
def hit := inspectRows ++ allocate

def assigned (b : BootConfig) (lo : PAddr) (k : Nat) : Bool :=
  k != 31 && !Resolve.below b (Buddy.buddyAddr lo k) && !Resolve.above b (Buddy.buddyAddr lo k)

def approach (b : BootConfig) (lo : PAddr) (k : Nat) :=
  if k = 31 then maximal else lookup b lo k

def trace (b : BootConfig) (lo : PAddr) (k : Nat) :=
  if assigned b lo k then code (approach b lo k) ++ inspectRows else code (approach b lo k)

def route (b : BootConfig) (lo : PAddr) (k : Nat) :=
  if assigned b lo k then trace b lo k ++ allocate else trace b lo k

/-- The successful lookup PCs already belong to Insert. Include only
    previously unchecked error instructions in this extension. -/
def rows := code (maximal ++ selectPool ++ locate ++ Resolve.error ++ status) ++ hit
theorem size : rows.length = 36 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.FrameAllocator.Probe
