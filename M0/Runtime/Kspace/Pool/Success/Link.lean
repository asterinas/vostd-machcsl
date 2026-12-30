import M0.Runtime.Kspace.Pool.Success.Boot
import M0.Runtime.Kspace.Pool.Success.Client
import M0.Runtime.Kspace.Pool.Success.Inventory
import M0.Runtime.Kspace.Pool.Success.Return
import M0.Runtime.Kspace.Pool.Split.Link

/-! A hit may be at any order between the request and the last
global bucket. Both outcomes reach balance with the same contract. -/
namespace M0.Runtime.Kspace.Pool.Success
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open FrameAllocator.Lists (Model)
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

theorem size : rows.length = 155 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2}
    {b : BootConfig} {m : Model} {s u : State} {r : RegMap} {a : PAddr}
    {req k : Nat}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
include hc bank p cov ram

theorem run (h : Ready b m req k a s r u) :
    ∃ t, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg (entry req k)
      (u.own cpu) rows exitPC (t.own cpu) ∧ Post b m req k a s r t := by
  rcases Nat.eq_or_lt_of_le h.lower with eq | lt
  · subst k
    exact direct cpu hc bank p cov ram h
  have d := h.detach p
  obtain ⟨v,first,step⟩ := Split.run (rsw := rsw) cpu hc bank p cov ram (d.split lt)
  obtain ⟨t,last,post⟩ := finish (rsw := rsw) cpu hc bank p cov ram h
    (.afterSplit p d lt h.dispatch step)
  rw [entry,Remove.exitPC,ite_eq_right (Nat.ne_of_lt lt)]
  exact ⟨t,first.append last,post⟩

theorem valid (h : Ready b m req k a s r u) :
    (contract (GF := GF) cpu b m req k a s r u).Valid phys (Tree.token cpu b rsw) cpu cfg := by
  obtain ⟨t,path,post⟩ := run (rsw := rsw) cpu hc bank p cov ram h
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply path.consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact post

end M0.Runtime.Kspace.Pool.Success
