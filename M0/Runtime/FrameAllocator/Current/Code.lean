import M0.Code.Advance
import M0.Code.AllocatorImage
import M0.Runtime.Atomic

/-! The SIE-clear path through OSTD's CpuId::current_racy. The
compressed branch skips the interrupt-disable path when SIE is clear. -/
namespace M0.Runtime.FrameAllocator.Current
open MachCSL M0.Early M0.Bare

def entry : PAddr := KA.currentRacy
def addressPC := rv_next% entry [3]
def loadPC := rv_next% entry [10]

def csrRows : Switch.Code :=
  [(entry, rv_row% KA.allocatorSnapshot [entry]),(rv_next% entry [1],rv_row% KA.allocatorSnapshot [rv_next% entry [1]]),
   ((rv_next% entry [2]),rv_row% KA.allocatorSnapshot [rv_next% entry [2]])]
def locate := rv_sites% KA.allocatorSnapshot [addressPC,loadPC]
def read := rv_sites% KA.allocatorSnapshot [loadPC,rv_next% entry [12]]
def sites := locate ++ read
def rows := csrRows ++ code sites

end M0.Runtime.FrameAllocator.Current
