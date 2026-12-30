import M0.Runtime.Kspace.Table.DirectMap.Enter.Proof

/-! Link a same-level mapping call to the guarded PTE lookup. No entry
is read or changed before this boundary. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Enter
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Pool.Transfer
open PadIntegral (Read)
open Cursor.Dfs.Start (Depth)
open Iris

set_option maxRecDepth 65536
set_option maxHeartbeats 2100000

variable {s t u : State} {d : Nat} {a limit pa : PAddr} {l : Depth} {m n : Memory}

open Iris.BI Iris.ProofMode

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (bank : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K)
include hc bank access

theorem run (h : Ready s a d limit pa) :
    ∃ t, Binary.path phys K cpu cfg entry (s.own cpu) rows exitPC (t.own cpu) ∧
      Post s t a d limit pa := by
  have beginPath := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (enterRun h)
  have dyn := Buddy.shiftAt cpu hc access shiftPC 11 13 11 shift (s := staged s d limit pa)
    (v := (first limit).word) (by exact (first limit).stride)
  have finishPath := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (finishRun h)
  exact ⟨_,(beginPath.append dyn).append finishPath,post h⟩

theorem valid (h : Ready s a d limit pa) :
    (contract (GF := GF) cpu s a d limit pa).Valid phys K cpu cfg := by
  obtain ⟨t,path,out⟩ := run cpu hc bank access h
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply path.consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact out

end M0.Runtime.Kspace.Table.DirectMap.Enter
