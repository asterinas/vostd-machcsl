import M0.Runtime.Kspace.Cache.Refill.Resume.Proof
import M0.Runtime.Kspace.Pool.Return.Proof
import M0.Runtime.Kspace.Cache.Complete.Link

/-! Both outcomes of balancing rejoin the same return path. -/
namespace M0.Runtime.Kspace.Cache.Refill.Resume
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 1500000

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    {s u : State} {r : RegMap} {d : Nat} {old a : PAddr} {hit : Bool}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K)
include hc bank access

theorem run (h : Ready s u r d old a hit) :
    ∃ t, Binary.path phys K cpu cfg entry (u.own cpu) rows (exitPC s) (t.own cpu) ∧
      Post s u t old a hit := by
  obtain ⟨v,exec,step⟩ := Pool.Return.run h.poolReady
  have first := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ exec
  rw [Pool.Return.exitPC,h.caller.ra,show jumpPc Enter.returnPC = Batch.entry by kernel_rfl] at first
  obtain ⟨t,last,done⟩ := Complete.run cpu hc bank access (h.complete step)
  exact ⟨t,first.append last,h.finish step done⟩

theorem valid (h : Ready s u r d old a hit) :
    (contract (GF := GF) cpu s u old a hit).Valid phys K cpu cfg := by
  obtain ⟨t,exec,post⟩ := run cpu hc bank access h
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply exec.consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact post

end M0.Runtime.Kspace.Cache.Refill.Resume
