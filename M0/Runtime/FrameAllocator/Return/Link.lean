import M0.Runtime.FrameAllocator.Return.Proof
import M0.Runtime.FrameAllocator.Submit.Spec

/-! The handoff frame occupies the same physical slots as metadata
initialization. Show that the iterator and log stores preserve them. -/
namespace M0.Runtime.FrameAllocator
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow Pools Iris
open Take (stack)

variable {r : RegMap} {m o : Memory} {s t : State}

theorem Take.Saved.transport (h : Saved r m)
    (copy : ∀ {a v}, Report.Word m a 8 v → Caller.first.toNat ≤ a.toNat →
      a.toNat+8 ≤ Caller.first.toNat+104 → Report.Word o a 8 v) : Saved r o :=
  fun c mem => copy (h c mem) (Caller.savedRange mem).1 (Caller.savedRange mem).2

theorem Take.Saved.log {lo hi : PAddr} (h : Saved r s.mem) (post : Feed.Log.Post s t lo hi) :
    Saved r t.mem := by
  apply h.transport
  intro a v old bound _
  apply post.keep old
  all_goals exact .inl (Nat.le_trans (by decide +kernel) bound)

theorem Begin.Post.saved {b : BootConfig} {c : Cursors} (h : Post b c s t) :
    Take.Saved (Take.called s.regs) t.mem := by
  obtain ⟨_,take,_,start⟩ := h.trace
  exact take.saved.keep start.writes

namespace Return

theorem ready (saved : Take.Saved (Take.called r) s.mem) (sp : s.regs.get 2 = stack)
    (base : r.get 2 = KernelInit.linked.second) : Ready (Take.called r) s :=
  ⟨saved,sp,base,rfl⟩

theorem Post.bounds (out : Post (Take.called r) s t) :
    t.regs.get 8 = r.get 10 ∧ t.regs.get 9 = r.get 11 :=
  ⟨out.regs 8 (by decide),out.regs 9 (by decide)⟩

theorem valid [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K) (h : Ready r s) :
    (contract (GF := GF) cpu r s).Valid phys K cpu cfg :=
  Segment.valid cpu hc bank access (run h)

end Return
end M0.Runtime.FrameAllocator
