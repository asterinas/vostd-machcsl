import M0.Runtime.Kspace.Table.DirectMap.Loop.Proof

/-! Compose the post-call register move and test, the largest-page
selector and the next argument stores, or stop before cursor destruction. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Loop
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris
open Cursor.Dfs.Start (Depth)

set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
open Iris.BI Iris.ProofMode
variable {s t u : State} {d : Nat} {pa va n limit : PAddr} {c : Mapper}

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K)
include hc image access

theorem runAt (h : ReadyAt c s d pa va n) (range : RangeAt pa va n) :
    ∃ t, Binary.path phys K cpu cfg (Mapper.returnPC c) (s.own cpu) (rowsAt c)
      (targetPCAt c n) (t.own cpu) ∧ PostAt c s t d pa va n := by
  have edge := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (backAt h)
  unfold PostAt targetPCAt
  by_cases eq : n = 0
  · rw [ite_eq_left eq] at edge
    simp only [ite_eq_left eq]
    exact ⟨_,Replay.Program.embedTransition edge (List.subset_append_left ..),rfl⟩
  rw [ite_eq_right eq] at edge
  simp only [ite_eq_right eq]
  obtain ⟨u,selected,ready,same,gp⟩ := Choose.runAt cpu hc image access h.choose
    range.nonzero (range.base eq)
  obtain ⟨t,call,out⟩ := Invoke.Next.runAt cpu hc image access ready
  exact ⟨t,edge.append (selected.append call),u,ready,same,gp,out⟩

theorem validAt (h : ReadyAt c s d pa va n) (range : RangeAt pa va n) :
    (contractAt (GF := GF) cpu c s d pa va n).Valid phys K cpu cfg := by
  obtain ⟨t,path,out⟩ := runAt cpu hc image access h range
  unfold Binary.Contract.Valid
  dsimp only [contractAt]
  apply path.consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact out

theorem run (h : Ready s d pa n) (range : Range limit pa n) :
    ∃ t, Binary.path phys K cpu cfg returnPC (s.own cpu) rows (targetPC n) (t.own cpu) ∧
      Post s t d pa n :=
  runAt cpu hc image access h range.toAt

theorem valid (h : Ready s d pa n) (range : Range limit pa n) :
    (contract (GF := GF) cpu s d pa n).Valid phys K cpu cfg :=
  validAt cpu hc image access h range.toAt

end M0.Runtime.Kspace.Table.DirectMap.Loop
