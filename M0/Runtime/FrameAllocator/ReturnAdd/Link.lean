import M0.Runtime.FrameAllocator.ReturnAdd.Proof
import M0.Runtime.Metadata.Borrow.Segment.Subword

/-! The one-byte unlock preserves the other three bytes of the
lock word. The disjoint ownership in the MachCSL precondition rules
out a second span shadowing just the low byte. -/
namespace M0.Runtime.FrameAllocator.ReturnAdd
open MachCSL M0.Early M0.Mapped Metadata Metadata.Borrow Allocation
open Iris Iris.BI Iris.ProofMode

variable {s t : State} {r : RegMap} {total : PAddr}

theorem Ready.whole (h : Ready r s total) (sep : View.separated s.mem) :
    Whole buddyLockPA 4 s.mem :=
  wholeWord sep ⟨_,h.locked⟩

theorem Post.keep {a k x} (out : Post r s t total) (old : Report.Word s.mem a k x)
    (size : apart buddySizePA 8 a k := by decide +kernel)
    (lock : apart buddyLockPA 1 a k := by decide +kernel) : Report.Word t.mem a k x := by
  obtain ⟨_,publish,release⟩ := out.writes
  exact release.keep (publish.keep old size) lock

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}

theorem path (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K) (h : Ready r s total)
    (whole : Whole buddyLockPA 4 s.mem) :
    ∃ t, Binary.path phys K cpu cfg entry (s.own cpu) rows exitPC (t.own cpu) ∧ Post r s t total := by
  obtain ⟨t,exec,out⟩ := run h whole
  exact ⟨t,Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ exec,out⟩

theorem valid (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K) (h : Ready r s total) :
    (contract (GF := GF) cpu r s total).Valid phys K cpu cfg := by
  unfold Binary.Contract.Valid
  dsimp only [contract,Segment.contract]
  intro img ok
  unfold State.own
  iintro ⟨Hw,Hc,Hclk,Hp,HK,⟨Hr,Hm⟩,HΦ⟩
  ihave %full := Segment.whole h.locked (by decide) $$ Hm
  have step := Segment.valid (post := fun t => Post r s t total) cpu hc bank access (run h full)
  unfold Binary.Contract.Valid at step
  dsimp only [Segment.contract] at step
  unfold State.own at step
  iapply step img ok
  iframe Hw Hc Hclk Hp HK Hr Hm HΦ

end M0.Runtime.FrameAllocator.ReturnAdd
