import M0.Runtime.Kspace.Table.Cursor.Proof

/-! Link the root handoff, verified preemption helper, level choice
and cursor construction call. The caller provides a mapped context. -/
namespace M0.Runtime.Kspace.Table.Cursor
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

open Iris Iris.BI Iris.ProofMode

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF} {s : State} {root limit : PAddr} {x : BitVec 32}
    {d : Nat} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (bank : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K)
include hc bank access

theorem run (h : Ready s root limit x d) :
    ∃ t, Binary.path phys K cpu cfg entry (s.own cpu) rows exitPC (t.own cpu) ∧
      Post s t root limit x d := by
  have invoke := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (invokeRun h)
  have start := Borrow.Guard.disabled cpu hc access (called s root d) .enter
  obtain ⟨u,exec,out⟩ := Borrow.Guard.runAt .enter (guardReady h)
  have target : jumpPc ((called s root d).regs.get 1) = resumePC := by
    change jumpPc resumePC = _
    decide +kernel
  rw [target] at exec
  have body := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ exec
  have held := saved h out
  have tail := (suffix held h.range h.room).path cpu hc bank access
  have same : code (inspect ++ alternatives ++ setup) = suffixRows := by
    simp only [suffixRows,selectRows,alternatives,code,List.map_append]
  rw [same] at tail
  exact ⟨_,(invoke.append (start.append body)).append tail,post held h.range h.room⟩

theorem valid (h : Ready s root limit x d) :
    (contract (GF := GF) cpu s root limit x d).Valid phys K cpu cfg := by
  obtain ⟨t,path,out⟩ := run cpu hc bank access h
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply path.consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact out

end M0.Runtime.Kspace.Table.Cursor
