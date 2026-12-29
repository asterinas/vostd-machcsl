import M0.Runtime.FrameAllocator.PushChunk.More.Spec
import M0.Runtime.FrameAllocator.PushChunk.Proof
import M0.Runtime.FrameAllocator.Probe.Existing.Link

namespace M0.Runtime.FrameAllocator.PushChunk.More
open MachCSL M0.Early Allocation Metadata Metadata.Borrow
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 1700000

variable {b : BootConfig} {s u v : State} {lo id prev len total tail : PAddr} {k : Nat}
    (p : Plan b) (h : Ready b s lo k prev id len total tail) (start : Start b s u lo k)

include p h start

theorem probe :
    Probe.Existing.Ready b u lo k id :=
  ⟨start.search p h.insert.small h.frame h.published h.tag,
    start.field p h.frame h.insert.small h.list.id,h.nonzero⟩

theorem list (step : Probe.Existing.Post u v) :
    PushFront.More.Occupied b v.mem k prev id len total tail := by
  have lay := PushFront.layout p h.frame h.insert.small
  have keep (off : PAddr) (ok : off ∈ [0,8,16,24]) {x : PAddr}
      (old : Word s.mem (PushFront.field k off) 8 x) :
      Word v.mem (PushFront.field k off) 8 x :=
    step.writes.keep (start.field p h.frame h.insert.small old ok)
      (.inl (Nat.le_trans (by decide +kernel) (lay.afterCounter off ok)))
  exact ⟨keep 0 (by decide) h.list.head,keep 8 (by decide) h.list.tail,
    keep 16 (by decide) h.list.length,keep 24 (by decide) h.list.id,
    step.writes.keep (start.keep p h.frame h.list.total) (by decide +kernel),
    step.writes.keep (start.descriptor p h.frame h.prior h.diff h.list.prev)
      (.inl (Nat.le_trans (by decide +kernel) (h.prior.afterDataAt p 1 (by decide))))⟩

theorem pushReady (step : Probe.Existing.Post u v) :
    PushFront.More.Ready b s.regs v lo k prev id len total tail := by
  have lay := PushFront.layout p h.frame h.insert.small
  have args := start.inputsOf h.insert.small h.frame
  refine ⟨(step.keeps 2 (by decide)).trans args.sp,(step.keeps 3 (by decide)).trans start.gp,
    (step.keeps 9 (by decide)).trans args.cursor,(step.keeps 19 (by decide)).trans args.size,
    (step.keeps 27 (by decide)).trans args.set,(start.saved lay).keep step.writes,
    h.insert.ret,h.insert.spAt,fun hit => step.writes.has (start.space hit),h.frame,h.insert.small,
    ownedAfter start.owned ?_,h.prior,h.diff,list p h start step,h.nonzero⟩
  exact fun {j _} old hj => step.writes.keep old
    (.inl (Nat.le_trans (by decide +kernel) (h.frame.afterDataAt p j hj)))

end M0.Runtime.FrameAllocator.PushChunk.More
