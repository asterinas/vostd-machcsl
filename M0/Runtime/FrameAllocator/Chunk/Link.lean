import M0.Runtime.FrameAllocator.Chunk.Proof
import M0.Runtime.FrameAllocator.Chunk.Arithmetic

/-! Link the dynamic SLL with both pieces of early execution. Its
range proof also establishes the order and alignment passed to
the set insertion function. -/
namespace M0.Runtime.FrameAllocator.Chunk
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

variable {s t : State} {first : Bool} {lo bytes : PAddr}

theorem ready (post : Lock.Post s t first lo bytes) (range : Buddy.Range lo bytes)
    (space : Walk.StackSpace s.mem) : Ready t lo bytes :=
  ⟨range,post.loop,post.index,fun hit => post.writes.has (space hit),post.locked⟩

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K)

include hc bank access

theorem path (h : Ready s lo bytes) :
    Binary.path phys K cpu cfg entry (s.own cpu) rows exitPC ((advanced s lo bytes).own cpu) := by
  have start := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (initRun s)
  have shift := Buddy.shift cpu hc access shiftPC 10 shiftRow (s := s.set 10 4096)
    rfl h.index h.range.capacity
  have call := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (advanceRun h)
  exact (start.append shift).append call

theorem valid (h : Ready s lo bytes) : (contract cpu s lo bytes).Valid phys K cpu cfg := by
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply (path cpu hc bank access h).consequence .rfl
  iintro H
  iexists advanced s lo bytes
  iframe H
  ipureintro
  exact postOf h

end M0.Runtime.FrameAllocator.Chunk
