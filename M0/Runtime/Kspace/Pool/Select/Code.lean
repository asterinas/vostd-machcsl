import M0.Code.PoolSelectImage
import M0.Runtime.Kspace.Pool.Miss.Search.Spec

/-! Only the branch accepting a larger order extends the miss window. -/
namespace M0.Runtime.Kspace.Pool.Select
open M0.Early

def accept := rv_sites% KA.poolSelectSnapshot
  [rv_pc% KA.localAllocChunk [176],rv_pc% KA.localAllocChunk [179]]
def extra := code accept

end M0.Runtime.Kspace.Pool.Select
