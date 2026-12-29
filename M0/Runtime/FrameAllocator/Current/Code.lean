import M0.Code.AllocatorImage
import M0.Runtime.Atomic

/-! The SIE-clear path through OSTD's CpuId::current_racy. The
compressed branch skips the interrupt-disable path when SIE is clear. -/
namespace M0.Runtime.FrameAllocator.Current
open MachCSL M0.Early M0.Bare

def entry : PAddr := KA.currentRacy
def addressPC := entry+8
def loadPC := entry+30

def csrRows : Switch.Code :=
  [(entry, rv_row% KA.allocatorSnapshot [entry]),(entry+4,rv_row% KA.allocatorSnapshot [entry+4]),
   (entry+6,rv_row% KA.allocatorSnapshot [entry+6])]
def locate := rv_sites% KA.allocatorSnapshot [addressPC,loadPC]
def read := rv_sites% KA.allocatorSnapshot [loadPC,entry+34]
def sites := locate ++ read
def rows := csrRows ++ code sites

end M0.Runtime.FrameAllocator.Current
