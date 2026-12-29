import M0.Runtime.Metadata.Construct.Proof

/-! Reuse the constructor for any nonempty range the iterator yields.
Only cells in that range must be fresh, so the contract can be applied
again after a previous disjoint segment has been initialized. -/
namespace M0.Runtime.Metadata.Construct
open MachCSL M0.Early M0.Mapped Allocation Borrow
open Iris Iris.BI Iris.ProofMode
open Scan (Interval model)

variable {s : State} {b : BootConfig} {x : Interval} {c : Pools.Cursors}
    {i : Scan.Item} {r : FreeRAM}

theorem ready (p : Plan b) (supply : Captured.Supply b c r)
    (inputs : Scan.Inputs (model b c) s.mem) (called : Scan.Called (model b c) i s)
    (fresh : Fresh b ((model b c).piece i) s.mem) :
    Ready b ((model b c).piece i) s :=
  ⟨Unused.ready p supply inputs called,.inl rfl,by decide +kernel,called.ret,fresh⟩

theorem validAt [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} {dst ra : PAddr}
    (q : SegmentKind) (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
    (h : ReadyAt dst ra b x s) :
    (contractAt (GF := GF) cpu q dst ra b x s).Valid phys (Tree.token cpu b rsw) cpu cfg := by
  obtain ⟨t,execution,post⟩ := pathAt (rsw := rsw) q cpu hc bank p cov ram h
  unfold Binary.Contract.Valid
  dsimp only [contractAt]
  apply Binary.path.consequence execution .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact post

theorem valid [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
    (h : Ready b x s) :
    (contract (GF := GF) cpu b x s).Valid phys (Tree.token cpu b rsw) cpu cfg :=
  validAt .early cpu hc bank p cov ram h

end M0.Runtime.Metadata.Construct
