import M0.Runtime.Kspace.Table.DirectMap.PTE.Vacant.Proof
import M0.Runtime.Kspace.Table.DirectMap.PTE.Setup.Link
import M0.Runtime.Kspace.Table.DirectMap.PTE.Count.Link

/-! Check the level of an untracked mapping item before consuming
the vacant PTE and incrementing the occupied count. -/
namespace M0.Runtime.Kspace.Table.DirectMap.PTE.Vacant
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

variable {s t u : State} {b : BootConfig} {d i : Nat} {l : Page} {a old pa va : PAddr} {n : BitVec 16} {exec : Bool}

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b)
    (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem run (h : Ready b s a d l old n pa i va exec) :
    ∃ t, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Setup.entry
      (s.own cpu) rows Count.exitPC (t.own cpu) ∧ Post b s t a d l old n i := by
  obtain ⟨u,start,out⟩ := Setup.run (rsw := rsw) cpu hc image p cov ram h.request
  obtain ⟨t,path,done⟩ := Count.run (rsw := rsw) cpu hc image p cov ram (h.count p out)
  exact ⟨t,start.append path,u,out,done⟩

theorem valid (h : Ready b s a d l old n pa i va exec) :
    (contract (GF := GF) cpu b s a d l old n i).Valid phys (Tree.token cpu b rsw) cpu cfg := by
  obtain ⟨t,path,done⟩ := run (rsw := rsw) cpu hc image p cov ram h
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply path.consequence .rfl
  iintro Ht
  iexists t
  iframe Ht
  ipureintro
  exact done

end M0.Runtime.Kspace.Table.DirectMap.PTE.Vacant
