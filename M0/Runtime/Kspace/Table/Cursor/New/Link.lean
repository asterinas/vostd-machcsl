import M0.Runtime.Kspace.Table.Cursor.New.Proof
import M0.Runtime.Metadata.Scan.Route

/-! Connect the caller and the checked cursor frame. -/
namespace M0.Runtime.Kspace.Table.Cursor.New
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

open Pool.Transfer
open PadIntegral (Read)

variable {s t u : State} {root limit : PAddr} {d : Nat} {m n : Memory}

open Iris

theorem fromCaller {x : BitVec 32} (h : Cursor.Ready s root limit x d)
    (out : Cursor.Post s t root limit x d) (depth : 240 ≤ d)
    (aligned : root.toNat % 4096 = 0) : Ready t root limit d :=
  ⟨out.toArgs,h.room,depth,aligned,out.space⟩

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (bank : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K)
include hc bank access

theorem runAt {source rank lo hi : PAddr} (h : Request s root d source rank lo hi) :
    ∃ t, Binary.path phys K cpu cfg entry (s.own cpu) rows exitPC (t.own cpu) ∧
      LookupState s t root d source rank lo hi :=
  ⟨_,Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (execute h),lookup h⟩

theorem run (h : Ready s root limit d) :
    ∃ t, Binary.path phys K cpu cfg entry (s.own cpu) rows exitPC (t.own cpu) ∧
      Post s t root limit d :=
  ⟨_,Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (execute h.request),post h⟩

theorem valid (h : Ready s root limit d) :
    (contract (GF := GF) cpu s root limit d).Valid phys K cpu cfg :=
  Route.valid cpu hc bank access ⟨_,.exactRun (execute h.request),post h⟩

end M0.Runtime.Kspace.Table.Cursor.New
