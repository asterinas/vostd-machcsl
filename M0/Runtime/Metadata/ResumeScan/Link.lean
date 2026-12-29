import M0.Runtime.Metadata.ResumeScan.Proof
import M0.Runtime.Metadata.Construct.Post

/-! Recover the iterator from the constructor ABI and the precise
stack and descriptor footprint of the completed segment. -/
namespace M0.Runtime.Metadata.ResumeScan
open MachCSL M0.Early M0.Mapped Allocation Scan Iris

set_option maxRecDepth 65536
set_option maxHeartbeats 1450000

variable {s t : State} {b : BootConfig} {m : Model} {i : Item} {x : Interval}

theorem inputsAfter (p : Plan b) (h : Inputs m s.mem) (post : Construct.Post b x s t) :
    Inputs m t.mem :=
  ⟨h.ordered,⟨⟨h.bounds.first.1,post.keep p h.bounds.first.2⟩,
    ⟨h.bounds.last.1,post.keep p h.bounds.last.2⟩⟩,
    ⟨⟨h.pools.first.1,post.keep p h.pools.first.2⟩,
      ⟨h.pools.cursor.1,post.keep p h.pools.cursor.2⟩,
      ⟨h.pools.second.1,post.keep p h.pools.second.2⟩,
      ⟨h.pools.last.1,post.keep p h.pools.last.2⟩⟩,
    ⟨post.keep p h.published.beginAt,post.keep p h.published.endAt⟩,post.space⟩

theorem ready (p : Plan b) (inputs : Inputs m s.mem) (called : Called m i s)
    (post : Construct.Post b (m.piece i) s t) : Ready m i t :=
  ⟨⟨(post.regs 2).trans called.sp,(post.regs 18).trans called.pools,
    (post.regs 19).trans called.buffer,(post.regs 20).trans called.cap,
    (post.regs 21).trans called.first,(post.regs 22).trans called.last⟩,
    inputsAfter p inputs post,(post.regs 24).trans called.offset,
    (post.regs 23).trans called.side,called.valid,
    ⟨⟨called.pending.start.1,post.keep p called.pending.start.2⟩,
      ⟨called.pending.stop.1,post.keep p called.pending.stop.2⟩⟩,post.ok⟩

theorem valid [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K) (h : Ready m i s) :
    (contract (GF := GF) cpu m i s).Valid phys K cpu cfg :=
  Route.valid cpu hc bank access (run h)

end M0.Runtime.Metadata.ResumeScan
