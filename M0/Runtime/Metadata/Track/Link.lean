import M0.Runtime.Metadata.Track.Proof
import M0.Runtime.Metadata.Borrow.Leave.Link

/-! Recover the two publication slots and the captured descriptor bounds
from the live allocator and borrow trace. No memory assumption is made
at the point where the callee returns. -/
namespace M0.Runtime.Metadata.Track
open MachCSL M0.Early M0.Mapped Allocation Borrow Iris
open FrameMeta (metaSP)
open Report (Word)
open Captured.Pool (moveFields)

set_option maxHeartbeats 2200000
set_option maxRecDepth 65536

variable {b : BootConfig} {c : Pools.Cursors} {i : PAddr}
    {origin s v w y x t z q out last : State} {n : BitVec 32} {xs : Bytes}

theorem ready (done : Descriptor.Done b origin xs s)
    (cells : FirstCells v.mem)
    (locked : Acquire.Post v w) (root : Root.Post w y) (walk : Writeback.Post y x)
    (published : Publish.Post x t KA.rootPageTable) (args : Captured.Args b t)
    (resumed : Resume.Post b t z) (wrote : Captured.FrameWrites z.mem q.mem)
    (finalState : Next.Ready b c q i) (left : Leave.Post s.regs n q out) :
    Ready out (region b) := by
  obtain ⟨_,lock,dec⟩ := left.trace
  have first := resumed.footprint args
  have frames := Publish.stackWrites walk
  rw [root.mem] at frames
  have upper : Has q.mem trackingPA 8 := ⟨0,finalState.untracked⟩
  have lower : Has t.mem trackingStartPA 8 :=
    published.writes.has (frames.has (locked.writes.has ⟨0,cells.lower⟩))
  have count := wrote.word (first.keep args.ready.count.2 (by decide +kernel))
  have saved := left.saved (18,192) (List.mem_of_getElem? (i := 3) rfl)
  refine ⟨left.value,left.stack.trans done.stack,saved.trans done.limit,
    ⟨finalState.start.1,left.keep finalState.start.2⟩,
    ⟨args.ready.count.1,left.keep count⟩,
    ⟨finalState.source.1,left.keep finalState.source.2⟩,
    dec.has (lock.has (wrote.shape.has (first.has lower))),
    dec.has (lock.has upper),fun hit => dec.has (lock.has (finalState.space hit))⟩

theorem fields {r : RegMap} {d : Region}
    (finalState : Next.Ready b c q i) (left : Leave.Post r n q out)
    (post : Post out last d) : Fields b last.mem c.low.tail 0 c.high.tail metaFrame := by
  obtain ⟨_,lock,dec⟩ := left.trace
  obtain ⟨_,_,lo,hi,localWrite⟩ := post.trace
  have after := moveFields (moveFields finalState.fields lock) dec
  exact moveFields (moveFields (moveFields after lo) hi) localWrite

theorem valid [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF} {d : Region}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K) (h : Ready s d) :
    (contract (GF := GF) cpu s d).Valid phys K cpu cfg :=
  Segment.valid cpu hc bank access (run h)

end M0.Runtime.Metadata.Track
