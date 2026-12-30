import M0.Runtime.Kspace.Pool.Transfer.Global.Return
import M0.Runtime.Kspace.Pool.Remove.Link
import M0.Runtime.Kspace.Pool.Split.Link
import M0.Runtime.Kspace.Pool.Finish.Link

/-! Join the search with the two hit continuations. They share the
descriptor drop and the same dynamic restore sequence. -/
namespace M0.Runtime.Kspace.Pool.Transfer.Global
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open FrameAllocator.Lists (Model)
open GlobalSearch (selected)
open Serve (granted block)
open Iris

set_option maxRecDepth 65536
set_option maxHeartbeats 2100000

theorem Popped.equal {b m d req k a s u v} (popped : Popped b m d req k a s u v)
    (eq : req = k) : Prepared b m d req k a s u v false := by
  subst k
  exact popped.direct

theorem popSubset (good : Bool) : GlobalReturn.rows good ⊆ GlobalReturn.allRows := by
  apply List.map_subset
  intro i hi
  cases good <;>
    simp only [GlobalReturn.sites,GlobalReturn.tag,GlobalReturn.allSites,Bool.false_eq_true,
      ite_true,ite_false,List.mem_append] at hi ⊢ <;> grind only

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2}
    {b : BootConfig} {m : Model} {s u v : State} {d req : Nat} {split : Bool}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
include hc bank p cov ram

theorem finish (h : Ready b m d req s) (hit : granted m req)
    (prepared : Prepared b m d req (selected m req) (block m req) s u v split) :
    ∃ t, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg (Finish.entry split)
      (v.own cpu) (Finish.rows ++ GlobalReturn.allRows)
      (jumpPc (s.regs.get 1)) (t.own cpu) ∧ Post b m d req s t := by
  obtain ⟨w,path,done⟩ := Finish.run (rsw := rsw) cpu hc bank p cov ram prepared.args
  obtain ⟨t,restore,post⟩ := pop h p hit prepared done
  have ret := Early.run_pathWith bank cpu cfg hc (Tree.access cpu hc b rsw) _ _ _ _ _ restore
  exact ⟨t,path.append (Replay.Program.embedTransition ret (popSubset true)),post⟩

theorem afterPop (h : Ready b m d req s) (hit : granted m req)
    (popped : Popped b m d req (selected m req) (block m req) s u v) :
    ∃ t, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg
      (Remove.exitPC req (selected m req)) (v.own cpu) (finishRows ++ GlobalReturn.allRows)
      (jumpPc (s.regs.get 1)) (t.own cpu) ∧ Post b m d req s t := by
  rw [finishRows,List.append_assoc,Remove.exitPC]
  rcases Nat.eq_or_lt_of_le (GlobalSearch.selected_spec m h.small).lower with eq | lt
  · rw [ite_eq_left eq]
    obtain ⟨t,path,post⟩ := finish (rsw := rsw) cpu hc bank p cov ram h hit (popped.equal eq)
    exact ⟨t,Replay.Program.embedTransition path (fun _ hi => List.mem_append_right _ hi),post⟩
  rw [ite_eq_right (Nat.ne_of_lt lt)]
  obtain ⟨w,first,step⟩ := Split.run (rsw := rsw) cpu hc bank p cov ram (popped.split lt)
  obtain ⟨t,last,post⟩ := finish (rsw := rsw) cpu hc bank p cov ram h hit
    (popped.afterSplit p lt step)
  exact ⟨t,first.append last,post⟩

theorem hitPath (h : Ready b m d req s) (hit : granted m req)
    (scan : Selected s u d req (selected m req)) :
    ∃ t, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg
      (exitSearch (selected m req)) (u.own cpu) (bodyRows ++ GlobalReturn.allRows)
      (jumpPc (s.regs.get 1)) (t.own cpu) ∧ Post b m d req s t := by
  obtain ⟨xs,eq⟩ := head h.small hit
  obtain ⟨v,detach,out⟩ := Remove.run (rsw := rsw) cpu hc bank p cov ram (h.remove p hit scan eq)
  obtain ⟨t,last,post⟩ := afterPop (rsw := rsw) cpu hc bank p cov ram h hit
    (h.popped p hit scan eq out)
  rw [exitSearch,Search.exitPC,ite_eq_left (show selected m req < 32 from hit),bodyRows,List.append_assoc]
  exact ⟨t,detach.append last,post⟩

end M0.Runtime.Kspace.Pool.Transfer.Global
