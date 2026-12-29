import M0.Runtime.Metadata.Mark.Call.Proof

namespace M0.Runtime.Metadata.Mark.Call
open MachCSL M0.Early M0.Mapped Allocation Borrow Pools M0.Regions.Normalize
open Iris Iris.BI Iris.ProofMode
open Cursors (afterMetadata)

variable {b : BootConfig} {c : Cursors} {done : List Kind} {n i : Nat}
    {r : FreeRAM} {s : State} {j : Job} {x : Region}

theorem valid [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
    (supply : Captured.Supply b c r) (pages : Cursors.Progress (afterMetadata b) c n)
    (h : Ready b c done j i x s) :
    (contract (GF := GF) cpu b c done j i s).Valid phys (Tree.token cpu b rsw) cpu cfg := by
  obtain ⟨t,execution,post⟩ := path (rsw := rsw) cpu hc bank p cov ram supply pages h
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply Binary.path.consequence execution .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact post

end M0.Runtime.Metadata.Mark.Call
