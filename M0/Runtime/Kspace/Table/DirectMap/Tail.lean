import M0.Runtime.Kspace.Table.DirectMap.Tail.Proof

/-! Lift the vacant-slot return path to the tail-call boundary.
The stack and the cursor are taken from the two different call
frames recorded in Ready. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Tail
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Metadata Metadata.Borrow Iris
open PadIntegral (Read)
open M0.Runtime.Kspace.Table.DirectMap.Enter (sp slots)

set_option maxRecDepth 65536
set_option maxHeartbeats 1700000

variable {s t : State} {r : RegMap} {d : Nat}

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K)
include hc image access

theorem run (h : Ready s r d) :
    ∃ t, Binary.path phys K cpu cfg entry (s.own cpu) rows exitPC (t.own cpu) ∧
      Post s t r :=
  ⟨_,Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (execute h),post s r⟩

theorem valid (h : Ready s r d) :
    (contract (GF := GF) cpu s r).Valid phys K cpu cfg :=
  Route.valid cpu hc image access ⟨_,.exactRun (execute h),post s r⟩

end M0.Runtime.Kspace.Table.DirectMap.Tail
