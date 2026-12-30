import M0.Runtime.Kspace.Table.DirectMap.PTE.Address.Proof

/-! Stop at the physical PTE store with its address and data
registers ready. The caller still owns the entire page. -/
namespace M0.Runtime.Kspace.Table.DirectMap.PTE.Address
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Iris
open PadIntegral (Read)

set_option maxRecDepth 65536
set_option maxHeartbeats 1600000

variable {s t u : State} {i : Nat} {a : PAddr}

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K)
include hc image access

theorem run (h : Ready s a i) :
    ∃ t, Binary.path phys K cpu cfg entry (s.own cpu) rows storePC (t.own cpu) ∧
      Post s t a i :=
  ⟨_,Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (execute h),post h⟩

theorem valid (h : Ready s a i) :
    (contract (GF := GF) cpu s a i).Valid phys K cpu cfg :=
  Route.valid cpu hc image access ⟨_,.exactRun (execute h),post h⟩

end M0.Runtime.Kspace.Table.DirectMap.PTE.Address
