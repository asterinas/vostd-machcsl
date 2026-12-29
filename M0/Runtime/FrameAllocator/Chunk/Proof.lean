import M0.Runtime.FrameAllocator.Chunk.Spec
import M0.Runtime.Metadata.Steps

/-! The source and destination registers of the shift coincide in
this copy of the loop. The block size is reused to advance the
physical address and subtract exactly the same number of bytes. -/
namespace M0.Runtime.FrameAllocator.Chunk
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Metadata Metadata.Borrow
open Buddy (order)

set_option maxRecDepth 65536
set_option maxHeartbeats 1300000

variable {s : State} {lo bytes : PAddr}

def shifted (s : State) (lo bytes : PAddr) := (s.set 10 4096).set 10 (length lo bytes)
def advanced (s : State) (lo bytes : PAddr) :=
  let u := ((shifted s lo bytes).set 26 (following lo bytes)).set 8 (rest lo bytes)
  ((u.set 10 Buddy.set).set 1 (callPC+(-4096))).set 1 returnPC

theorem initRun (s : State) :
    Early.run entry s init imageBank = some (shiftPC,s.set 10 4096) := by kernel_rfl

theorem advanceRun (h : Ready s lo bytes) :
    Early.run advancePC (shifted s lo bytes) advance imageBank =
      some (exitPC,advanced s lo bytes) := by
  have addr : length lo bytes + s.regs.get 11 = following lo bytes := by rw [h.loop.arg]; rfl
  have left : s.regs.get 8 - length lo bytes = rest lo bytes := by rw [h.loop.size]; rfl
  apply Instruction.link (ops :=
    [⟨advancePC,advancePC+4,.core (.simple (.add 26 10 11))⟩,
     ⟨advancePC+4,advancePC+6,.core (.simple (.sub 8 8 10))⟩,
     ⟨advancePC+6,callPC,.core (.simple (.add 10 0 9))⟩,
     ⟨callPC,callPC+4,.core (.simple (.auipc 1 0xfffff))⟩,
     ⟨callPC+4,returnPC,.core (.jalr 1 1 0x5c4)⟩]) (by kernel_rfl)
  erw [Segment.add (following lo bytes) (by exact addr),Steps.sub (rest lo bytes) (by exact left),
    PadIntegral.move Buddy.set (by exact h.loop.set),PadIntegral.core 1 (callPC+(-4096))]
  kernel_rfl

theorem postOf (h : Ready s lo bytes) : Post s (advanced s lo bytes) lo bytes :=
  ⟨⟨⟨h.loop.sp,h.loop.gp,rfl,h.loop.set,h.loop.sum,h.loop.flag,h.loop.one,h.loop.bias,
    h.loop.lock,h.loop.ones,h.loop.twos,h.loop.fours,h.loop.factor⟩,h.loop.arg⟩,
    rfl,rfl,rfl,h.index,h.space,h.locked,rfl⟩

end M0.Runtime.FrameAllocator.Chunk
