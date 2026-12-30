import M0.Runtime.Kspace.Table.DirectMap.Replace.Pass.Proof

/-! The replacement call preserves the caller's output pointer in
x8, the item in x12 and any unrelated caller or callee memory. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Replace.Pass
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Pool.Transfer
open Iris

set_option maxRecDepth 65536
set_option maxHeartbeats 1950000

variable {s t u v : State} {d n : Nat} {a limit guard pte idx : PAddr} {m : Memory}

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K)
include hc image access

theorem run (h : Ready s n guard pte idx) :
    ∃ t, Binary.path phys K cpu cfg fieldPC (s.own cpu) (code pass) exitPC (t.own cpu) ∧
      Post s t n guard pte idx :=
  ⟨_,Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (execute h),post h⟩

theorem valid (h : Ready s n guard pte idx) :
    (contract (GF := GF) cpu s n guard pte idx).Valid phys K cpu cfg :=
  Route.valid cpu hc image access ⟨_,.exactRun (execute h),post h⟩

end M0.Runtime.Kspace.Table.DirectMap.Replace.Pass
