import M0.Runtime.Metadata.Borrow.PageEntry.Proof
import M0.Runtime.Program

namespace M0.Runtime.Metadata.Borrow.PageEntry
open MachCSL M0.Early M0.Mapped Allocation Iris

theorem covered (ad : Bool) : ∀ x ∈ Early.code (sites ad), x ∈ rows := by
  intro x hx
  cases ad <;>
    simp only [rows,extra,sites,pathAD,ite_true,Bool.false_eq_true,ite_false,
      Early.code,List.map_append,List.mem_append] at hx ⊢ <;>
    grind only

theorem valid [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    {s : State} {a : PAddr} {ext : BitVec 8} {exec : Bool}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K) (h : Ready s a ext exec) :
    (contract (GF := GF) cpu s a ext exec).Valid phys K cpu cfg :=
  Replay.Program.embedTransition
    (Segment.valid (post := fun t => Post s t a ext exec) cpu hc bank access (run h))
    (covered (enabled ext))

end M0.Runtime.Metadata.Borrow.PageEntry
