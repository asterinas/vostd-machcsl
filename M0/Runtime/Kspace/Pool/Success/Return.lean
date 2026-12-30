import M0.Runtime.Kspace.Pool.Success.Proof
import M0.Runtime.Kspace.Pool.Finish.Link
import M0.Runtime.Kspace.Pool.BalanceCall.Link

/-! The two hit paths share the debit, drop, global allocation
return and exact-size branch into the pool balancing function. -/
namespace M0.Runtime.Kspace.Pool.Success
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open FrameAllocator.Lists (Model)

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2}
    {b : BootConfig} {m : Model} {s u v : State} {r : RegMap} {a : PAddr}
    {req k : Nat} {split : Bool}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)

include hc bank p cov ram

theorem finish (h : Ready b m req k a s r u) (d : Prepared b m req k a s v split) :
    ∃ t, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg (Finish.entry split)
      (v.own cpu) exactRows exitPC (t.own cpu) ∧ Post b m req k a s r t := by
  have access := Tree.access cpu hc b rsw
  obtain ⟨w,first,done⟩ := Finish.run (rsw := rsw) cpu hc bank p cov ram d.args
  have edit := d.effect.trans (finishEffect p d.args done)
  obtain ⟨y,steps,ret⟩ := GlobalReturn.run true (returnReady h edit done.spAt)
  have restore := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ steps
  obtain ⟨t,last,call⟩ := BalanceCall.path cpu hc bank access
    (BalanceCall.ready ret h.choice.small h.choice.requested h.choice.bytes)
  exact ⟨t,first.append (restore.append last),postOf p h d done ret call⟩

theorem direct (h : Ready b m req req a s r u) :
    ∃ t, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg (entry req req)
      (u.own cpu) rows exitPC (t.own cpu) ∧ Post b m req req a s r t := by
  obtain ⟨t,path,post⟩ := finish (rsw := rsw) cpu hc bank p cov ram h
    (.direct (h.detach p) h.dispatch)
  rw [entry,Remove.exitPC,ite_eq_left rfl]
  exact ⟨t,Replay.Program.embedTransition path (fun _ hi => List.mem_append_right _ hi),post⟩

end M0.Runtime.Kspace.Pool.Success
