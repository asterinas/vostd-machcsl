import M0.Runtime.Kspace.Table.Cursor.New.Return.Proof
import M0.Runtime.Kspace.Table.Cursor.New.Return.View
import M0.Runtime.Metadata.Scan.Route

/-! The cursor epilogue accepts arbitrary callback payloads and
the saved return address. The caller needs no particular RAM size
or hard-coded stack address. -/
namespace M0.Runtime.Kspace.Table.Cursor.New.Return
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Pool.Transfer
open PadIntegral (Read)

set_option maxRecDepth 65536
set_option maxHeartbeats 2100000

variable {s t u : State} {r q : RegMap} {d : Nat} {source lo hi rank limit : PAddr} {m n : Memory}

open Iris

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (bank : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K)
include hc bank access

theorem runAt (h : ReadyAt s r d source lo hi rank) :
    ∃ t, Binary.path phys K cpu cfg entry (s.own cpu) rows (jumpPc (r.get 1)) (t.own cpu) ∧
      PostAt s t r d source lo hi rank :=
  ⟨_,Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (execute h),post h⟩

theorem validAt (h : ReadyAt s r d source lo hi rank) :
    (contractAt (GF := GF) cpu s r d source lo hi rank).Valid phys K cpu cfg :=
  Route.valid cpu hc bank access ⟨_,.exactRun (execute h),post h⟩

theorem run (h : Ready s r d limit) :
    ∃ t, Binary.path phys K cpu cfg entry (s.own cpu) rows (jumpPc (r.get 1)) (t.own cpu) ∧
      Post s t r d limit :=
  runAt cpu hc bank access h

theorem valid (h : Ready s r d limit) :
    (contract (GF := GF) cpu s r d limit).Valid phys K cpu cfg :=
  validAt cpu hc bank access h

end M0.Runtime.Kspace.Table.Cursor.New.Return
