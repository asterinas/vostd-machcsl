import M0.Runtime.FrameAllocator.Insert.Proof

namespace M0.Runtime.FrameAllocator.Insert
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

variable {b : BootConfig} {s t : State} {lo : PAddr} {k : Nat}

theorem Post.keep {a n x} (out : Post s t lo k) (old : Report.Word s.mem a n x)
    (save : apart (physical (sp+88)) 104 a n := by decide +kernel)
    (scratch : apart (physical dst) 16 a n := by decide +kernel) :
    Report.Word t.mem a n x := by
  obtain ⟨_,one,two⟩ := out.trace
  exact two.keep (one.keep old save) scratch

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K)

include hc bank access

theorem path (h : Ready s lo k) (pub : Track.Published (Track.region b) s.mem)
    (f : Slot.Frame b lo) :
    ∃ t, Binary.path phys K cpu cfg entry (s.own cpu) rows exitPC (t.own cpu) ∧ Post s t lo k := by
  obtain ⟨t,exec,out⟩ := Insertion.Entry.path cpu hc bank access linked (inputs h) pub f
  exact ⟨_,exec,out.spAt,out.gp.trans h.gp,out.cursor,out.addr,out.unused,out.order,out.bytes,
    out.set,out.saved,out.space,out.trace⟩

theorem valid (h : Ready s lo k) (pub : Track.Published (Track.region b) s.mem)
    (f : Slot.Frame b lo) :
    (contract (GF := GF) cpu s lo k).Valid phys K cpu cfg := by
  obtain ⟨t,exec,out⟩ := path cpu hc bank access h pub f
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply exec.consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact out

end M0.Runtime.FrameAllocator.Insert
