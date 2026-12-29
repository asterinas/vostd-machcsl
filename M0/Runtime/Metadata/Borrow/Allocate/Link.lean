import M0.Runtime.Metadata.Borrow.Allocate.Proof

namespace M0.Runtime.Metadata.Borrow.Allocate
open MachCSL M0.Early M0.Mapped Pools Allocation Iris
open Reserve (Level)

variable {s t u v w : State} {c : Cursors} {a : Arena} {f : CallFrame}

theorem linearAfter {basePtr startPtr start root base : PAddr}
    (setup : Setup.Post s t basePtr startPtr) (index : Index.Post t u start root)
    (lookup : Lookup.Post u v base 0) (post : Reserve.Post v w) :
    w.regs.get 23 = Setup.direct := by
  rw [post.regs,lookup.regs,index.regs,setup.regs]
  rfl

theorem valid [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K) (h : Choose.Ready s c)
    (fields : Fields a s.mem c.low.tail 1 c.high.tail f)
    (linear : s.regs.get 23 = Setup.direct) (l : Level := .root) :
    (contract (GF := GF) cpu s c l).Valid phys K cpu cfg :=
  Replay.Program.embedTransition
    (Segment.valid (post := fun t => Post s t c l) cpu hc bank access
      (run l h fields linear)) (covered l c)

end M0.Runtime.Metadata.Borrow.Allocate
