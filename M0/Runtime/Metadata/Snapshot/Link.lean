import M0.Runtime.Metadata.Snapshot.Proof
import M0.Runtime.Metadata.Track.Link

/-! Instantiate the allocator view from the final mapping iteration,
including every page-table allocation performed in the loop. -/
namespace M0.Runtime.Metadata.Snapshot
open MachCSL M0.Early M0.Mapped Allocation Borrow
open Iris Iris.BI Iris.ProofMode

set_option maxHeartbeats 1600000
set_option maxRecDepth 65536

variable {b : BootConfig} {c : Pools.Cursors} {i : PAddr}
    {q out s t : State} {r : RegMap} {n : BitVec 32} {d : Track.Region}
    {a : Pools.Arena} {low high : PAddr}

theorem ready (finalState : Next.Ready b c q i) (left : Leave.Post r n q out)
    (track : Track.Post out s d) : Ready s b c.low.tail c.high.tail :=
  ⟨track.allocator,track.one,track.sp,track.space,Track.fields finalState left track⟩

theorem Post.published (post : Post s t a low high) (track : Track.Post out s d) :
    Track.Published d t.mem :=
  ⟨post.keep track.published.beginAt,post.keep track.published.endAt⟩

theorem Post.bounds (post : Post s t a low high) (track : Track.Post out s d) :
    Track.Bounds d t.mem :=
  ⟨⟨track.bounds.first.1,post.keep track.bounds.first.2⟩,
   ⟨track.bounds.last.1,post.keep track.bounds.last.2⟩⟩

theorem valid [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K) (h : Ready s a low high) :
    (contract (GF := GF) cpu s a low high).Valid phys K cpu cfg := by
  have step := Atomic.allocatorValidWith cpu hc access entry amo 12 10 11
  have set := Atomic.Update.liftWith step (takeLock h)
  have copied := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (execute h)
  unfold Binary.Contract.Valid
  dsimp only [contract,rows]
  apply Binary.path.consequence (set.append copied) .rfl
  iintro H
  iexists result s a low high
  iframe H
  ipureintro
  exact postOf h

end M0.Runtime.Metadata.Snapshot
