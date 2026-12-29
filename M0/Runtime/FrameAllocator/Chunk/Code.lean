import M0.Code.AllocatorImage
import M0.Runtime.FrameAllocator.Lock.Code

/-! Call the set insertion function with the selected order, and
after its normal return either repeat the calculation or leave. -/
namespace M0.Runtime.FrameAllocator.Chunk
open MachCSL M0.Bare M0.Early

def entry := Lock.exitPC
def shiftPC := entry+2
def advancePC := entry+6
def callPC := entry+14
def returnPC := callPC+8
def exitPC := KA.insertChunk
def donePC := returnPC+0xb8

def init := rv_sites% KA.allocatorSnapshot [entry,shiftPC]
def shiftRow := rv_row% KA.allocatorSnapshot [shiftPC]
def advance := rv_sites% KA.allocatorSnapshot [advancePC,returnPC]
def resume := rv_sites% KA.allocatorSnapshot [returnPC,returnPC+4]
def rows := code init ++ [(shiftPC,shiftRow)] ++ code advance

theorem size : (rows ++ code resume).length = 9 ∧
    ((rows ++ code resume).map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.FrameAllocator.Chunk
