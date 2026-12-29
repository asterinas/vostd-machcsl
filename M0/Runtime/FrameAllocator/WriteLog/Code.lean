import M0.Memory.FrameMeta.Execute
import M0.Runtime.FrameAllocator.Feed.Code

/-! Reuse the existing ELF slices for the logger. Only the calling
context changes when it is reached from allocator initialization. -/
namespace M0.Runtime.FrameAllocator.WriteLog
open MachCSL M0.Early FrameMeta

def fallbackPC := KA.writeLog+0x32
def recordPC := KA.writeLog+0x46
def pick := Sites.fallback.take 7
def pairs := Sites.fallback.drop 7
def sites := Sites.dispatch ++ Sites.fallback
def rows := code sites ++ logRows

end M0.Runtime.FrameAllocator.WriteLog
