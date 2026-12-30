import M0.Runtime.Kspace.Pool.Finish.Preserve
import M0.Runtime.Metadata.Borrow.Slot.Link

/-! Both entrances converge before the debit. Supply the two dynamic
translations separately, then instantiate both with one tree token. -/
namespace M0.Runtime.Kspace.Pool.Finish
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open Detach (Target)

set_option maxRecDepth 65536
set_option maxHeartbeats 2200000

variable {b : BootConfig} {s : State} {a sp total base : PAddr} {req : Nat} {split : Bool}
    [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (p : Plan b) {rsw : Nat → BitVec 2} (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)

include hc bank

namespace At
variable (src : Target) (tbl : Insertion.Table base (cap src)) (safe : Safe base (cap src))

include tbl

theorem debitPath (access : Mapped.Access cpu cfg K)
    (h : Ready b s split req a sp total base (cap src)) :
    Binary.path phys K cpu cfg (debitPC src) ((chosen s a base).own cpu) (debitRows src)
      (clearPC src) ((debited src s req a total base).own cpu) := by
  have read := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (readRun src tbl h)
  have shift := Buddy.shiftAt cpu hc access (shiftPC src) 11 11 9 (shiftRow src)
    (s := loaded s a total base) (v := -Buddy.size req) (shiftAmount src h)
    (by cases src <;> rfl) (by cases src <;> decide +kernel) (by decide)
    (by cases src <;> decide +kernel)
  have commit := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (commitRun src tbl h)
  cases src <;> exact (read.append shift).append commit

include p safe

theorem runAt (access : Mapped.Access cpu cfg K)
    (ref : Claim.Dynamic cpu cfg K (Slot.va a 5) (Slot.pa b a 5))
    (vtable : Claim.Dynamic cpu cfg K (Slot.va a 6) (Slot.pa b a 6))
    (h : Ready b s split req a sp total base (cap src)) :
    ∃ t, Binary.path phys K cpu cfg (entry src split) (s.own cpu) (rows src) (exitPC src)
      (t.own cpu) ∧ Post b s t req a sp total base (cap src) := by
  have choice := Route.path cpu hc bank access (chooseRun src h)
  have debit := debitPath cpu hc bank src tbl access h
  have room : Has (debited src s req a total base).mem (Slot.pa b a 5) 8 :=
    (show Has s.mem _ _ from ⟨_,h.ref⟩).put _ _ _
  have clear := Fill.store cpu hc access (s := debited src s req a total base) ref
    (clearPC src) (clearRow src) 20 0 40 0 (congrArg (· + 40) h.cursor) rfl room
    (by cases src <;> rfl) (by cases src <;> decide +kernel)
  have call := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (callRun src h)
  obtain ⟨t,drop,post⟩ := Drop.run cpu hc bank access p ref vtable (dropReady src tbl safe p h)
  refine ⟨t,?_,postOf src tbl safe p h post⟩
  cases src <;> exact ((choice.append debit).append (clear.append call)).append drop

include cov ram

theorem run (h : Ready b s split req a sp total base (cap src)) :
    ∃ t, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg (entry src split)
      (s.own cpu) (rows src) (exitPC src) (t.own cpu) ∧ Post b s t req a sp total base (cap src) :=
  runAt cpu hc bank p src tbl safe (Tree.access cpu hc b rsw)
    (Slot.dynamic cpu hc p cov ram h.frame 5 (by decide))
    (Slot.dynamic cpu hc p cov ram h.frame 6 (by decide)) h

theorem valid (h : Ready b s split req a sp total base (cap src)) :
    (contract (GF := GF) src cpu b s split req a sp total base).Valid phys
      (Tree.token (GF := GF) cpu b rsw) cpu cfg := by
  obtain ⟨t,path,post⟩ := run (rsw := rsw) cpu hc bank p cov ram src tbl safe h
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply path.consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact post

end At

include p cov ram

theorem run (h : Ready b s split req a sp total) :
    ∃ t, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg (entry split)
      (s.own cpu) rows exitPC (t.own cpu) ∧ Post b s t req a sp total :=
  At.run cpu hc bank p cov ram .shared Detach.globalTable (by unfold At.Safe; decide +kernel) h

theorem valid (h : Ready b s split req a sp total) :
    (contract (GF := GF) cpu b s split req a sp total).Valid phys
      (Tree.token (GF := GF) cpu b rsw) cpu cfg :=
  At.valid cpu hc bank p cov ram .shared Detach.globalTable (by unfold At.Safe; decide +kernel) h

end M0.Runtime.Kspace.Pool.Finish
