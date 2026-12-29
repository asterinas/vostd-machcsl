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
def rankPC := Insert.entry + 0x276
def locatePC := entry + 4
def resumePC := entry + 30
def ptrPC := entry + 36
def readPC := entry + 38
def checkPC := entry + 40
def storePC := ListId.exitPC .probe
def exitPC := Insert.entry + 0x120

def window : Binary.Snapshot :=
  [⟨entry.toNat,46,0x8163c6016c107d0c6562e15901014503770080e7000180970808013545b3955205321a4e0064d5134a051e091f63⟩,
   ⟨rankPC.toNat,22,0x4603bbd5018d843300591c13eaa902e3eb2564e3457d⟩,
   ⟨storePC.toNat,8,0x650c04c59f63ec10⟩]

def test := rv_sites% window [entry,locatePC]
def rank := rv_sites% window [rankPC,rankPC+10]
def selectPool := rv_sites% window [rankPC+10,rankPC+20]
def locate := rv_sites% window [locatePC,resumePC]
def status := rv_sites% window [resumePC,ptrPC]
def ptr := rv_sites% window [ptrPC,readPC]
def tag := rv_row% window [readPC]
def check := rv_sites% window [checkPC,entry+44]
def store := rv_sites% window [storePC,storePC+6]

def selectSites (k : Nat) := if k = 0 then test else test ++ rank ++ selectPool
def maximal := test ++ rank
def untilLookup (k : Nat) := selectSites k ++ locate
def lookup (b : BootConfig) (lo : PAddr) (k : Nat) :=
  untilLookup k ++ Resolve.trace b (Buddy.buddyAddr lo k) ++ status
def inspectRows := code ptr ++ [(readPC,tag)] ++ code check
def comparePC := entry + 44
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
