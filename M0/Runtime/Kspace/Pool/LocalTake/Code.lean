import M0.Runtime.Kspace.Pool.Divide.Code
import M0.Runtime.Kspace.Pool.Finish.At
import M0.Runtime.Kspace.Pool.LocalReturn.Spec
import M0.Runtime.Kspace.Pool.LocalBalance.Spec

/-! Only the local allocator's new instructions. The descriptor lookup,
drop callback, test of the return tag and call to balance are shared
with paths already linked into the caller. -/
namespace M0.Runtime.Kspace.Pool.LocalTake
open MachCSL M0.Early FrameAllocator

def splitExtra := code (Divide.setup .hart) ++
  (Divide.beforeLookup .hart ++ code (Divide.resume .hart) ++ Divide.claimRows .hart ++
   Divide.idRows .hart ++ Divide.linkRows .hart)
def finishExtra := code (Finish.At.exactPath .hart ++ Finish.At.splitPath .hart) ++
  Finish.At.debitRows .hart ++ Finish.At.callRows .hart
def extra := splitExtra ++ finishExtra ++ LocalReturn.extra ++ LocalBalance.extra

end M0.Runtime.Kspace.Pool.LocalTake
