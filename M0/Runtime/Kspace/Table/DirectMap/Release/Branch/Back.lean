import M0.Runtime.Kspace.Table.DirectMap.Release.Branch.Base

/-! A completed recursive call resumes at the decrement, including
the case where there is no lower entry to read. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Release.Branch
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Cursor.Dfs.Start (Slice Depth)
open Cursor.Dfs
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 32768
set_option maxHeartbeats 2500000

variable {b : BootConfig} {s t u v w : State} {a child : PAddr} {d i : Nat} {r : Slice} {f : Bytes}

variable {lo : Nat}

theorem further : code Scan.decrement ⊆ code body := by
  rw [show code body = code read ++ code Scan.decrement by kernel_rfl]
  exact fun _ hit => List.mem_append_right _ hit

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image ram

theorem back (region : Memset.Region b.ram a 4096) (args : Scan.Args s a (i+1) lo)
    (pos : lo ≤ i) (hi : i < 512)
    (leaves : ∀ j, lo ≤ j → j < i → Scan.Leaf (Table.Enter.selected f j)) :
    ∃ t, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg stepPC
       iprop(s.own cpu ∗ block a 4096 f) (code body) finishPC
       iprop(t.own cpu ∗ block a 4096 f) ∧ Scan.Post s t lo := by
  have access := Tree.access cpu hc b rsw
  have trace := Scan.resume imageBank args pos hi
  have out := Scan.lowered s a i
  by_cases last : lo = i
  · rw [ite_eq_left last] at trace
    rw [last]
    have one := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ trace
    exact ⟨_,Replay.Program.embedTransition (one.frame _) (fun _ hit => further hit),out⟩
  rw [ite_eq_right last] at trace
  have start := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ trace
  have lower : lo < i := by omega
  obtain ⟨t,path,result⟩ := Scan.runRange cpu hc access ram region (Scan.lowerArgs args lower)
    lower (by omega) leaves
  exact ⟨t,Replay.Program.embedTransition ((start.frame _).append path)
    (fun _ hit => (List.mem_append.mp hit).elim (fun h => further h) id),
    result.count,fun k hk => (result.keeps k hk).trans (out.keeps k hk),result.mem.trans out.mem⟩

end M0.Runtime.Kspace.Table.DirectMap.Release.Branch
