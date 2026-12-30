import M0.Runtime.Kspace.Table.Leave.Proof
import M0.Runtime.Kspace.Table.Unlock.Link
import M0.Runtime.Metadata.Borrow.Guard.Link

/-! The constructor release and the preemption helper use the same
current mapping. The saved caller frame determines the exit address. -/
namespace M0.Runtime.Kspace.Table.Leave
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Iris Iris.BI Iris.ProofMode
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 1900000

variable {b : BootConfig} {r : RegMap} {s : State} {a sp : PAddr} {x : BitVec 32}

theorem primary (live : Enter.Live s a sp 512) (parent : s.regs.get 8 = Slot.va a 0)
    (frame : Slot.Frame b a) (byte : Has s.mem (Unlock.flag b a) 1)
    (gp : s.regs.get 3 = KA.cpuLocal) (guard : Word s.mem (physical KA.preemptInfo) 4 (x+1))
    (layout : Layout sp) (saved : Saved r sp s.mem) (oldSP : sp + 112 = r.get 2) :
    Ready b r s a sp x := by
  refine ⟨live.stack,parent,live.frame,frame,byte,⟨?_,?_⟩,?_,?_,layout,saved,oldSP⟩
  · rw [Borrow.Guard.counter,gp]
    decide +kernel
  · rw [Borrow.Guard.counter,gp]
    exact guard
  all_goals rw [counter,Borrow.Guard.counter,gp]; decide +kernel

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem run (h : Ready b r s a sp x) :
    ∃ t, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg entry (s.own cpu)
      rows (exitPC r) (t.own cpu) ∧ Post b r s t a x := by
  have access := Tree.access cpu hc b rsw
  have read := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (readRun h)
  have store := Unlock.runSlot (rsw := rsw) cpu hc image p cov ram (unlockReady h)
  have jal := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (callRun b s a)
  have disabled := Borrow.Guard.disabled cpu hc access (called b s a) .leave
  obtain ⟨t,exec,out⟩ := Borrow.Guard.runAt .leave (releaseReady p h)
  have target : jumpPc ((called b s a).regs.get 1) = resumePC := by
    change jumpPc resumePC = _
    decide +kernel
  rw [target] at exec
  have body := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ exec
  have last := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (popRun p h out)
  exact ⟨_,((((read.append store).append jal).append (disabled.append body)).append last),
    post p h out⟩

theorem valid (h : Ready b r s a sp x) :
    (contract (GF := GF) cpu b r s a x).Valid phys (Tree.token cpu b rsw) cpu cfg := by
  obtain ⟨t,path,out⟩ := run (rsw := rsw) cpu hc image p cov ram h
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply path.consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact out

end M0.Runtime.Kspace.Table.Leave
