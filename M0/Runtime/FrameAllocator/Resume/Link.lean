import M0.Runtime.FrameAllocator.Resume.Proof
import M0.Runtime.FrameAllocator.Resume.Carry

/-! Post-call continuation. Its next PC depends on whether
the current table row still has a nonempty interval to offer. -/
namespace M0.Runtime.FrameAllocator.Resume
open MachCSL M0.Early M0.Mapped Metadata Metadata.Borrow Allocation Iris
open Scan (Interval)
open FrameAllocator.Iterator (Item successor)

variable {n j : Nat} {p : Pair} {d : Interval} {x : Item} {s : State}
    [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}

theorem path (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K) (h : Ready n j p d x s) :
    ∃ t, Binary.path phys K cpu cfg entry (s.own cpu) rows (Iterator.dest (successor p d x))
      (t.own cpu) ∧ Iterator.Post n j p d (successor p d x) s t := by
  obtain ⟨t,execution,post⟩ := run h
  exact ⟨t,execution.path cpu hc bank access,post⟩

theorem valid (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K) (h : Ready n j p d x s) :
    (contract (GF := GF) cpu n j p d x s).Valid phys K cpu cfg :=
  Route.valid cpu hc bank access (run h)

end M0.Runtime.FrameAllocator.Resume
