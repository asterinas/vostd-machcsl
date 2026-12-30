import M0.Runtime.Kspace.Pool.Choose.Proof
import M0.Runtime.Kspace.Pool.Remove.Link
import M0.Runtime.Kspace.Pool.BalanceCall.Link

/-! Reuse the live descriptor mapping for the pop and for all
ordinary machine steps in the allocator's exhaustion branch. -/
namespace M0.Runtime.Kspace.Pool.Choose
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open GlobalSearch (selected)

set_option maxRecDepth 65536
set_option maxHeartbeats 2300000

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2}
    {b : BootConfig} {m : Lists.Model} {req : Nat} {s : State} {r : RegMap}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)

include hc bank p cov ram

theorem run (h : Ready b m req s r) :
    ∃ t, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg (entry m req) (s.own cpu)
      rows (exitPC m req) (t.own cpu) ∧ Post b m req s r t := by
  by_cases hit : selected m req < 32
  · have ne := GlobalSearch.selected_nonempty h.small hit
    obtain ⟨a,xs,head⟩ := List.exists_cons_of_ne_nil ne
    obtain ⟨t,exec,done⟩ := Remove.run (rsw := rsw) cpu hc bank p cov ram (h.remove hit head)
    rw [entry,GlobalSearch.exitPC,ite_eq_left hit,exitPC,ite_eq_left hit]
    exact ⟨t,Replay.Program.embedTransition exec (fun _ hi => List.mem_append_left _ hi),
      .hit hit head done⟩
  have bound : selected m req ≤ 32 := (GlobalSearch.selected_spec m h.small).upper
  have none : selected m req = 32 := by omega
  have access := Tree.access cpu hc b rsw
  obtain ⟨u,ret,saved⟩ := GlobalReturn.run false h.saved
  obtain ⟨t,exec,done⟩ := BalanceCall.path cpu hc bank access
    (BalanceCall.ready saved h.small h.requested h.bytes)
  have first := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ ret
  rw [entry,GlobalSearch.exitPC,ite_eq_right hit,exitPC,ite_eq_right hit]
  exact ⟨t,Replay.Program.embedTransition (first.append exec) (fun _ hi => List.mem_append_right _ hi),
    .empty none saved done⟩

theorem valid (h : Ready b m req s r) :
    (contract (GF := GF) cpu b m req s r).Valid phys (Tree.token cpu b rsw) cpu cfg := by
  obtain ⟨t,path,post⟩ := run (rsw := rsw) cpu hc bank p cov ram h
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply path.consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact post

end M0.Runtime.Kspace.Pool.Choose
