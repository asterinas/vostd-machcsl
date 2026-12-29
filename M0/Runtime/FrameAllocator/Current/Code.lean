import M0.Runtime.Atomic

/-! The SIE-clear path through OSTD's CpuId::current_racy. The
compressed branch skips the interrupt-disable path when SIE is clear. -/
namespace M0.Runtime.FrameAllocator.Current
open MachCSL M0.Early M0.Bare

def entry : PAddr := 0xffffffff80266102
def addressPC := entry+8
def loadPC := entry+30

def window : Binary.Snapshot :=
  [⟨entry.toNat,36,0x45898082410895328e0d8b0606132fc585930002661700025597850eed11890910002573⟩]

def csrRows : Switch.Code :=
  [(entry, rv_row% window [entry]),(entry+4,rv_row% window [entry+4]),
   (entry+6,rv_row% window [entry+6])]
def locate := rv_sites% window [addressPC,loadPC]
def read := rv_sites% window [loadPC,entry+34]
def sites := locate ++ read
def rows := csrRows ++ code sites

end M0.Runtime.FrameAllocator.Current
