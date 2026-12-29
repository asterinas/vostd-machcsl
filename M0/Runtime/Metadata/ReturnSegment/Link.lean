import M0.Runtime.Metadata.ReturnSegment.Proof

/-! A successful return leaves the iterator's saved state and all
descriptor cells outside the 24-byte result area untouched. -/
namespace M0.Runtime.Metadata.ReturnSegment
open MachCSL M0.Early M0.Mapped Allocation Borrow Iris
open Scan (Interval)
open FrameMeta (metaSP)

variable {k : SegmentKind} {dest ra : PAddr} {r : RegMap} {s t : State} {x : Interval} {onePage : Bool}

theorem PostAt.ptr (h : PostAt dest r s t x) (ptr : r.get 2 = metaSP) : t.regs.get 2 = metaSP :=
  (h.regs 2 (by decide)).trans ptr

theorem PostAt.keep {a : PAddr} {k : Nat} {v : BitVec (8*k)}
    (h : PostAt dest r s t x) (old : Report.Word s.mem a k v)
    (sep : apart (physical dest) 24 a k := by decide +kernel) :
    Report.Word t.mem a k v :=
  h.writes.keep old sep

theorem PostAt.cell {b : BootConfig} {a : PAddr} (h : PostAt dest r s t x) (p : Plan b)
    (frame : Slot.Frame b a) (old : Slot.Cell b s.mem a) : Slot.Cell b t.mem a :=
  old.keep h.writes (frame.below p (by rcases h.dest with rfl | rfl <;> decide +kernel))

theorem validAt [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K) (h : ReadyAt k dest ra onePage r s x) :
    (contractAt (GF := GF) cpu k dest ra onePage r s x).Valid phys K cpu cfg :=
  Segment.valid cpu hc bank access (runAt h)

theorem valid [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K) (h : Ready onePage r s x) :
    (contract (GF := GF) cpu onePage r s x).Valid phys K cpu cfg :=
  validAt cpu hc bank access h

end M0.Runtime.Metadata.ReturnSegment
