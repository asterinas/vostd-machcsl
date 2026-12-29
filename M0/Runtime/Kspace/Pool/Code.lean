import M0.Code.PoolImage
import M0.Runtime.FrameAllocator.Immediate
import M0.Runtime.Kspace.Next.Spec

/-! CPU-local pool and stack locations for the first refill. The frame
adjustment comes from the actual compressed entry instruction. -/
namespace M0.Runtime.Kspace.Pool
open MachCSL M0.Early

def frameShift {width : Nat} := BitVec.signExtend width (rv_addi% KA.poolSnapshot [KA.poolAlloc])
def stack := Next.allocSP + frameShift
def borrowPA := physical KA.localPool
def tagPA := physical (stack + 8)

end M0.Runtime.Kspace.Pool
