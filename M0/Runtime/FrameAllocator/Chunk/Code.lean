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
def exitPC := callPC+(-4096)+0x5c4
def donePC := returnPC+0xb8

def window : Binary.Snapshot :=
  [⟨entry.toNat,22,0x5c4080e7fffff09785268c0900b50d3300c515336505⟩,
   ⟨returnPC.toNat,6,0xcd99c85d85ea⟩]

def init := rv_sites% window [entry,shiftPC]
def shiftRow := rv_row% window [shiftPC]
def advance := rv_sites% window [advancePC,returnPC]
def resume := rv_sites% window [returnPC,returnPC+4]
def rows := code init ++ [(shiftPC,shiftRow)] ++ code advance

theorem size : (rows ++ code resume).length = 9 ∧
    ((rows ++ code resume).map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.FrameAllocator.Chunk
