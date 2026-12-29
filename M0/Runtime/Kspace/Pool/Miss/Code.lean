import M0.Code.PoolMissImage
import M0.Runtime.Kspace.Pool.Code
import M0.Runtime.Kspace.Pool.Cells

/-! The local BuddySet has eighteen orders. An order-three request
searches only orders 3 through 17. Each 32-byte list has a size field
at offset 16. The load address and value are checked on every visit. -/
namespace M0.Runtime.Kspace.Pool.Miss
open MachCSL M0.Early

def frameShift {width : Nat} :=
  BitVec.signExtend width (rv_addi% KA.poolMissSnapshot [KA.localAllocChunk])
def stack := Pool.stack + frameShift

end M0.Runtime.Kspace.Pool.Miss
