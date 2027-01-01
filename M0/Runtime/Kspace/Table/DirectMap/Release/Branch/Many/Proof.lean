import M0.Runtime.Kspace.Table.DirectMap.Release.Branch.Many.Step

/-! Iterate over the entire slice and release the parent at the
common epilogue. The stack bound is independent of the number of pointers. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Release.Branch
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Cursor.Dfs.Start (Slice Depth)
open Cursor.Dfs
open Report (Word)
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 32768
set_option maxHeartbeats 2500000

namespace Many
variable {allow : PAddr → Prop}
variable {b : BootConfig} {s t u v w z : State} {a child q : PAddr} {d i j n : Nat}
    {r : Slice} {f : Bytes} {m m' : Memory}

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem scan (h : Ready b s a d r allow f)
    (cur : Loop b s t a d r allow f n) (lo : r.first < n) (hi : n ≤ r.stop) :
    ∃ u, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg startPC
      iprop(t.own cpu ∗ block a 4096 f) Branch.program finishPC
      iprop(u.own cpu ∗ block a 4096 f) ∧ Loop b s u a d r allow f r.first := by
  induction n generalizing t with
  | zero => omega
  | succ i ih =>
    obtain ⟨u,path,out⟩ := step (rsw := rsw) cpu hc image p cov ram h cur
      (Nat.le_of_lt_succ lo) hi
    by_cases stop : r.first = i
    · rw [ite_eq_left stop] at path
      exact ⟨u,path,stop.symm ▸ out⟩
    rw [ite_eq_right stop] at path
    obtain ⟨v,rest,done⟩ := ih out (by omega) (by omega)
    exact ⟨v,Replay.Program.embedTransition (path.append rest)
      (fun _ hit => (List.mem_append.mp hit).elim id id),done⟩

theorem runMixed (h : Ready b s a d r allow f) :
    ∃ z, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg entryPC
      iprop(s.own cpu ∗ block a 4096 f) Branch.program (jumpPc (s.regs.get 1))
      iprop(z.own cpu ∗ block a 4096 f) ∧ Complete b s z a d r allow f := by
  obtain ⟨t,path,enter⟩ := Enter.run (rsw := rsw) cpu hc image p cov ram h.toReady
  obtain ⟨u,body,done⟩ := scan (rsw := rsw) cpu hc image p cov ram h
    (Loop.start enter h.room) (Slice.indices h.valid).1 (Nat.le_refl _)
  obtain ⟨z,back,out⟩ := Finish.run (rsw := rsw) cpu hc image p cov ram (done.finish h)
  refine ⟨_,Replay.Program.embedTransition (((path.frame _).append body).append (back.frame _)) ?_,
    done.complete h p out⟩
  intro row hit
  simp only [Branch.program,Release.rows,List.mem_append] at hit ⊢
  grind only

theorem valid (h : Ready b s a d r allow f) :
    (contract (GF := GF) cpu b s a d r allow f).Valid phys (Tree.token cpu b rsw) cpu cfg := by
  obtain ⟨z,path,out⟩ := runMixed (rsw := rsw) cpu hc image p cov ram h
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply path.consequence .rfl
  iintro H
  iexists z
  iframe H
  ipureintro
  exact out

end Many
end M0.Runtime.Kspace.Table.DirectMap.Release.Branch
