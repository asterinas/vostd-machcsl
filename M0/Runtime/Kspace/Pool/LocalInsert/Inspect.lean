import M0.Runtime.Kspace.Pool.LocalInsert.Check

namespace M0.Runtime.Kspace.Pool.LocalInsert.Check
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Metadata Metadata.Borrow FrameAllocator
open FrameAllocator.Insertion
open Report (Word)
open Iris

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

variable {b : BootConfig} {s t u : State} {lo base sp old source : PAddr} {k : Nat}

theorem labelAfter (h : Ready b s lo base sp k old source)
    (writes : Writes s.mem t.mem (physical (dst sp)) 16) :
    Word t.mem (field base k 24) 8 old :=
  writes.keep h.label (.inl (Nat.le_trans h.stack.scratch
    (Nat.le_trans h.table.above (h.table.bounds h.small 24).1)))

theorem countAfter (h : Ready b s lo base sp k old source)
    (writes : Writes s.mem t.mem (physical (dst sp)) 16) :
    Word t.mem ListId.counter 8 source :=
  writes.keep h.count (.inl (Nat.le_trans h.stack.scratch (by decide +kernel)))

theorem inspectAt [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (p : Plan b) (access : Mapped.Access cpu cfg K)
    (dyn : ∀ {x}, Slot.Frame b x → Claim.Dynamic cpu cfg K (Slot.va x 7) (Slot.pa b x 7))
    (h : Ready b s lo base sp k old source) :
    ∃ t, Binary.path phys K cpu cfg (entry+120) (s.own cpu) (trace b lo k)
      (Inspect.target entry (reached b lo k) old) (t.own cpu) ∧
      Inspect.Checked s t base sp k (idOf old source) old (reached b lo k) := by
  exact Lookup.path cpu hc bank p access dyn Select.rankLinked linked rfl rfl
    ⟨Select.inputs h.toInputs,h.ptr,h.cursor,h.size,h.frame.aligned,h.pub,h.space,h.stack,
      h.tag,⟨h.table.legalAt k h.small 24,h.label⟩,Nat.le_trans h.table.above
        (h.table.bounds h.small 24).1⟩

end M0.Runtime.Kspace.Pool.LocalInsert.Check
