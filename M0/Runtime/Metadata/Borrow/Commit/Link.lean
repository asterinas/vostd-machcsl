import M0.Runtime.Metadata.Borrow.Commit.Proof
import M0.Runtime.Metadata.Borrow.Choose.Link

namespace M0.Runtime.Metadata.Borrow.Commit
open MachCSL M0.Early M0.Mapped Pools Allocation Iris
open Reserve (Level)

variable {s t : State} {c : Cursors}

theorem afterChoose {a : Arena} {f : CallFrame} (h : Choose.Ready s c)
    (fields : Fields a s.mem c.low.tail 1 c.high.tail f)
    (linear : s.regs.get 23 = Setup.direct) (picked : Choose.Post s t c) : Ready t c := by
  refine ⟨(picked.keeps 21 (by decide)).trans h.alloc,(picked.keeps 23 (by decide)).trans linear,
    ?_,?_,picked.slot,picked.value,?_,?_⟩
  · rw [picked.mem]; exact fields.whole
  · rw [picked.mem]; exact fields.flag
  · intro k
    cases k
    · exact h.low.aligned
    exact h.high.aligned
  intro k
  rw [picked.mem]
  cases k
  · exact ⟨_,h.low.first.2⟩
  exact ⟨_,h.high.first.2⟩

theorem valid [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K) (h : Ready s c) (l : Level := .root) :
    (contract (GF := GF) cpu s c l).Valid phys K cpu cfg :=
  Replay.Program.embedTransition
    (Segment.valid (post := fun t => Post s t c l) cpu hc bank access (run l h)) (covered l c)

end M0.Runtime.Metadata.Borrow.Commit
