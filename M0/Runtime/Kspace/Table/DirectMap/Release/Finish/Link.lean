import M0.Runtime.Kspace.Table.DirectMap.Release.Finish.Proof
import M0.Runtime.Kspace.Table.Unlock.Link

/-! Use the live descriptor mapping for the release, then return through
the saved stack frame with the original global and thread pointers. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Release.Finish
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 2600000

variable {b : BootConfig} {s u t : State} {a : PAddr} {d : Nat}

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem run (h : Ready b s u a d) :
    ∃ t, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg finishPC (u.own cpu)
      tail (jumpPc (s.regs.get 1)) (t.own cpu) ∧ Post b s u t a := by
  have store := Unlock.runSlot (rsw := rsw) cpu hc image p cov ram h.unlock
  have path := Early.run_pathWith image cpu cfg hc (Tree.access cpu hc b rsw)
    _ _ _ _ _ (pop p h)
  exact ⟨_,store.append path,post h⟩

theorem valid (h : Ready b s u a d) :
    (contract (GF := GF) cpu b s u a).Valid phys (Tree.token cpu b rsw) cpu cfg := by
  obtain ⟨t,path,out⟩ := run (rsw := rsw) cpu hc image p cov ram h
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply path.consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact out

end M0.Runtime.Kspace.Table.DirectMap.Release.Finish
