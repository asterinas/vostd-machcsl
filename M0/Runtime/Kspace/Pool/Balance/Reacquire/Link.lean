import M0.Runtime.Kspace.Pool.Balance.Reacquire.Proof
import M0.Runtime.Kspace.Pool.Balance.Unlocked.Order

/-! A local allocation can feed either transfer call. The lock
operation comes after the unlocked size and order computations. -/
namespace M0.Runtime.Kspace.Pool.Balance.Reacquire
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

def dispatchRows (d : Bool) := Unlocked.towardRows ++ rows d

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    {s : State} {p : Inputs} {d : Bool} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (bank : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K)
include hc bank access

theorem run (h : Ready s p d) :
    ∃ t, Binary.path phys K cpu cfg (acquirePC d) (s.own cpu) (rows d) (transferPC d) (t.own cpu) ∧
      Post s t p d := by
  have start := lock cpu hc bank access d h.unlocked
  have stop := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (storeRun h)
  exact ⟨_,start.append stop,postOf h⟩

theorem valid (h : Ready s p d) :
    (contract cpu s p d).Valid phys K cpu cfg := by
  obtain ⟨t,path,post⟩ := run cpu hc bank access h
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply path.consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact post

theorem dispatch (h : Unlocked.Ready s p) (area : Area s.mem p) (step : p.move = some d) :
    ∃ t, Binary.path phys K cpu cfg entry (s.own cpu) (dispatchRows d) (transferPC d) (t.own cpu) ∧
      Post s t p d := by
  obtain ⟨u,start,pending⟩ := Unlocked.toward cpu hc bank access h step
  have ready : Ready u p d := ⟨pending.toValue,by rw [pending.mem]; exact area⟩
  obtain ⟨t,stop,done⟩ := run cpu hc bank access ready
  refine ⟨_,start.append stop,done.args,fun k hk =>
    (done.keeps k hk).trans (pending.keeps k hk),done.locked,done.guard,done.tag,?_⟩
  rw [← pending.mem]
  exact done.writes

end M0.Runtime.Kspace.Pool.Balance.Reacquire
