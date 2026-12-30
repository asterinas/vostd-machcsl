import M0.Runtime.Kspace.Table.DirectMap.PTE.Return.Proof
import M0.Runtime.Kspace.Table.DirectMap.PTE.Return.Client
import M0.Runtime.Metadata.Scan.Route

/-! Discharge the final five instructions after publishing the PTE.
The restored state is independent of the encoding's A/D policy. -/
namespace M0.Runtime.Kspace.Table.DirectMap.PTE.Return
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)

set_option maxRecDepth 32768
set_option maxHeartbeats 1800000

open PadIntegral (Read)
open Cursor.Dfs.Start (Depth)

variable {b : BootConfig} {s t u v : State} {m m' : Memory} {a limit old : PAddr}
    {d k : Nat} {n : BitVec 16}

variable {w x : State} {r : RegMap} {word : PAddr} {i : Nat}
open Setup (sp parent slots)

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K)
include hc image access

theorem run (h : Ready s r d) :
    ∃ t, Binary.path phys K cpu cfg entry (s.own cpu) rows (jumpPc (r.get 1)) (t.own cpu) ∧
      Post s t r :=
  ⟨_,Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (execute h),post s r⟩

theorem valid (h : Ready s r d) :
    (contract (GF := GF) cpu s r).Valid phys K cpu cfg :=
  Route.valid cpu hc image access ⟨_,.exactRun (execute h),post s r⟩

end M0.Runtime.Kspace.Table.DirectMap.PTE.Return
