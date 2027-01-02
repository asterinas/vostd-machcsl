import M0.Runtime.Kspace.Table.Boot.KernelOnce.Proof

/-! Connect the ordinary frame, retrying compare-exchange, publication
and stack restoration at the actual branch destinations. -/
namespace M0.Runtime.Kspace.Table.Boot.KernelOnce
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Pool.Transfer (Slots)
open Report (Word)
open PadIntegral (Read)
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 2600000

variable {s t u : State} {d : Nat} {va pa ra value : PAddr}

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (image : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K)
include hc image access

theorem slow (h : Ready s d va pa value ra) :
    Binary.path phys K cpu cfg KA.kernelTableSlow (s.own cpu) slowRows ra
      ((finished s d va pa value).own cpu) := by
  have begin := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (prepare h)
  have store := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (publishRun h)
  have pop := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (restoreRun h)
  exact begin.append ((acquire cpu hc access h).append (store.append pop))

theorem valid (h : Ready s d va pa value ra) :
    (contract (GF := GF) cpu s d pa value ra).Valid phys K cpu cfg := by
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply (slow cpu hc image access h).consequence .rfl
  iintro H
  iexists finished s d va pa value
  iframe H
  ipureintro
  exact post h

end M0.Runtime.Kspace.Table.Boot.KernelOnce
