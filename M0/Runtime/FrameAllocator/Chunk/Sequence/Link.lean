import M0.Runtime.FrameAllocator.Chunk.Sequence.Proof
import M0.Runtime.FrameAllocator.Lists.Link

/-! End-to-end insertion for one arbitrary nonempty interval. The
machine revisits the same order calculation and comes back with a
strictly smaller byte count until the actual BEQ selects unlock. -/
namespace M0.Runtime.FrameAllocator.Chunk.Sequence
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Buddy (order)
open Lists (Model)
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 2100000

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cfg : MConf} {rsw : Nat → BitVec 2} {b : BootConfig} {img : Image} {r : RegMap}
    {lo bytes stop : PAddr} {s t : State} {first : Bool} {model : Model}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
    (ok : Buddy.ImageOK img)

include hc bank p cov ram

theorem one (call : Invoked s t first lo bytes) (ready : Lists.Ready b t lo (order lo bytes) model) :
    ∃ u v, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Insert.entry
      (t.own cpu) body (resumePC lo bytes) (v.own cpu) ∧
      Lists.Post b t u lo (order lo bytes) model ∧ Resumed u v lo bytes := by
  obtain ⟨u,enter,step⟩ := Lists.path (rsw := rsw) cpu hc bank p cov ram ready
  obtain ⟨v,leave,post⟩ := afterRestore call step.returned.toRestored
  exact ⟨u,v,enter.append
    (Early.run_pathWith bank cpu cfg hc (Tree.access cpu hc b rsw) _ _ _ _ _ leave),step,post⟩

include ok

theorem path (call : Invoked s t first lo bytes)
    (ready : Ready b img r lo bytes stop model t.mem) :
    ∃ w, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Insert.entry (t.own cpu)
      rows ReturnAdd.entry (w.own cpu) ∧ Post b r lo bytes stop model t w := by
  suffices ∀ fuel : Nat, bytes.toNat < fuel →
      ∃ w, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Insert.entry (t.own cpu)
        rows ReturnAdd.entry (w.own cpu) ∧ Post b r lo bytes stop model t w from
    this _ (Nat.lt_succ_self _)
  intro fuel
  induction fuel generalizing s t first lo bytes model with
  | zero => omega
  | succ fuel ih =>
    intro enough
    obtain ⟨u,v,exec,out,back⟩ := one (rsw := rsw) cpu hc bank p cov ram call (ready.request call)
    have live := ready.advance call.range out
    by_cases done : rest lo bytes = 0
    · rw [resumePC,ite_eq_left done] at exec
      have finish := back.returned out.returned ready.saved call.locked
      rw [lastCharge model done] at finish
      have all := live.prior
      rw [ready.complete call.range done] at all
      refine ⟨v,Replay.Program.embedTransition exec (fun _ hit => List.mem_append_left _ hit),
        finish,model.add lo (order lo bytes),?_⟩
      rw [back.mem]
      exact ⟨.last call.range out done,out.lists,all,lastCharge model done⟩
    rw [resumePC,ite_eq_right done] at exec
    obtain ⟨x,y,again,eq,inputs⟩ := revisitPath (b := b) (rsw := rsw) cpu hc bank ok back done
      live.ro out.returned.space (out.returned.locked call.locked)
    rw [← eq] at live
    have less := back.progress.decrease
    obtain ⟨w,after,tail⟩ := ih inputs live (by omega)
    have route := (exec.append again).append after
    obtain ⟨final,trace,lists,all,amount⟩ := tail.trace
    have finish := tail.ready
    rw [charge] at finish amount
    rw [eq] at trace
    refine ⟨w,Replay.Program.embedTransition route ?_,finish,final,
      .step call.range out done trace,lists,all,amount⟩
    intro row hit
    exact (List.mem_append.mp hit).elim _root_.id _root_.id

theorem valid (call : Invoked s t first lo bytes)
    (ready : Ready b img r lo bytes stop model t.mem) :
    (contract (GF := GF) cpu b r lo bytes stop model t).Valid phys (Tree.token cpu b rsw) cpu cfg := by
  obtain ⟨w,exec,post⟩ := path (rsw := rsw) cpu hc bank p cov ram ok call ready
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply exec.consequence .rfl
  iintro H
  iexists w
  iframe H
  ipureintro
  exact post

end M0.Runtime.FrameAllocator.Chunk.Sequence
