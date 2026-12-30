import M0.Runtime.Kspace.Table.DirectMap.Invoke.Proof

/-! A call to the mapping routine consumes one full page increment.
The remaining physical byte count and the next virtual target are
computed without truncation, including the higher-level case. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Invoke
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Pool.Transfer
open PadIntegral (Read)
open Cursor.Dfs.Start (Depth)
open Iris

set_option maxRecDepth 65536
set_option maxHeartbeats 1900000

variable {s t u : State} {d : Nat} {limit : PAddr} {l : Depth} {m n : Memory}

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (bank : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K)
include hc bank access

theorem run (h : Ready s d limit l) :
    ∃ t, Binary.path phys K cpu cfg advancePC (s.own cpu) (code invoke) exitPC (t.own cpu) ∧
      Post s t d limit l :=
  Next.run cpu hc bank access h.next

theorem valid (h : Ready s d limit l) :
    (contract (GF := GF) cpu s d limit l).Valid phys K cpu cfg :=
  Next.valid cpu hc bank access h.next

end M0.Runtime.Kspace.Table.DirectMap.Invoke
