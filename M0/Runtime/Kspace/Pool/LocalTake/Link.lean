import M0.Runtime.Kspace.Pool.LocalTake.Proof
import M0.Runtime.Kspace.Pool.Detach.Link
import M0.Runtime.Kspace.Pool.Divide.Link
import M0.Runtime.Kspace.Pool.Finish.Link
import M0.Runtime.Kspace.Pool.LocalReturn.Link

/-! Link the selected local bucket to the actual caller return PC.
The path includes the split loop exactly when a larger block was
selected. Both paths execute the 18-order debit and callback. -/
namespace M0.Runtime.Kspace.Pool.LocalTake
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open FrameAllocator.Lists (Model)
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 1900000

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2}
    {b : BootConfig} {s u v : State} {r : RegMap} {d req k : Nat}
    {a base : PAddr} {xs : List PAddr} {g l : Model} {split : Bool}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
    (h : Ready b s r d req k a xs base g l)

include hc bank p cov ram h

theorem finish (prep : Prepared b s u d req k a base g l split) :
    ∃ t, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg (Finish.At.entry .hart split)
      (u.own cpu) exactRows (jumpPc (r.get 1)) (t.own cpu) ∧ Post b s t r d req k a base g l := by
  obtain ⟨v,path,done⟩ := Finish.At.run (rsw := rsw) cpu hc bank p cov ram .hart
    h.detach.table h.safe prep.args
  obtain ⟨t,ret,back⟩ := LocalReturn.run cpu hc bank (Tree.access cpu hc b rsw) true
    (restore p h prep done)
  exact ⟨t,path.append ret,returned p h prep done back⟩

theorem afterDetach (post : Detach.Post b s u req k a xs (l.tag k) base) :
    ∃ t, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg
      (Detach.Target.hart.exitPC req k) (u.own cpu) afterRows (jumpPc (r.get 1))
      (t.own cpu) ∧ Post b s t r d req k a base g l := by
  rw [Detach.Target.exitPC]
  rcases Nat.eq_or_lt_of_le h.detach.le with eq | lt
  · rw [ite_eq_left eq]
    obtain ⟨t,path,done⟩ := finish (rsw := rsw) cpu hc bank p cov ram h (h.direct p post eq)
    exact ⟨t,Replay.Program.embedTransition path (fun _ hi => List.mem_append_right _ hi),done⟩
  rw [ite_eq_right (Nat.ne_of_lt lt)]
  obtain ⟨v,first,step⟩ := Divide.run (rsw := rsw) .hart cpu hc bank p cov ram (h.divide p post lt)
  obtain ⟨t,last,done⟩ := finish (rsw := rsw) cpu hc bank p cov ram h (h.afterSplit p post lt step)
  exact ⟨t,first.append last,done⟩

theorem run :
    ∃ t, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg entry (s.own cpu)
      rows (jumpPc (r.get 1)) (t.own cpu) ∧ Post b s t r d req k a base g l := by
  obtain ⟨u,path,post⟩ := Detach.run (rsw := rsw) .hart cpu hc bank p cov ram h.detach
  obtain ⟨t,rest,done⟩ := afterDetach (rsw := rsw) cpu hc bank p cov ram h post
  exact ⟨t,path.append rest,done⟩

theorem valid :
    (contract (GF := GF) cpu b s r d req k a base g l).Valid phys
      (Tree.token cpu b rsw) cpu cfg := by
  obtain ⟨t,exec,post⟩ := run (rsw := rsw) cpu hc bank p cov ram h
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply exec.consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact post

end M0.Runtime.Kspace.Pool.LocalTake
