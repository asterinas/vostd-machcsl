import M0.Runtime.Kspace.Table.DirectMap.Empty.Proof

/-! Link the empty-guard path to the mapped instruction contract. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Empty
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris

set_option maxRecDepth 32768
set_option maxHeartbeats 1800000

variable {s : State} {d : Nat}
variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K)
include hc image access

theorem run (h : Ready s d) :
    ∃ t, Binary.path phys K cpu cfg entry (s.own cpu) rows exitPC (t.own cpu) ∧ Post s t :=
  ⟨_,Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (execute h),post s⟩

theorem valid (h : Ready s d) :
    (contract (GF := GF) cpu s).Valid phys K cpu cfg :=
  Segment.valid cpu hc image access ⟨_,execute h,post s⟩

end M0.Runtime.Kspace.Table.DirectMap.Empty
