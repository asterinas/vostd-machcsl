import M0.Runtime.Kspace.Table.DirectMap.Choose.Proof

/-! Contract for the largest-page iterator, including rejection
on either misalignment or insufficient remaining length. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Choose
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris
open Cursor.Dfs.Start (Depth)

set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
open Iris.BI Iris.ProofMode
variable {s t : State} {d : Nat} {pa va n : PAddr} {l k q : Page}
variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K)
include hc image access

theorem validAt {c : Mapper} (h : ReadyAt c s d pa va n) (nz : va ≠ 0) (base : Page.base.Fits pa va n) :
    (contractAt (GF := GF) cpu c s d pa va n).Valid phys K cpu cfg := by
  obtain ⟨t,path,post⟩ := runAt cpu hc image access h nz base
  unfold Binary.Contract.Valid
  dsimp only [contractAt]
  apply path.consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact post

theorem valid (h : Ready s d pa va n) (nz : va ≠ 0) (base : Page.base.Fits pa va n) :
    (contract (GF := GF) cpu s d pa va n).Valid phys K cpu cfg :=
  validAt cpu hc image access h nz base

end M0.Runtime.Kspace.Table.DirectMap.Choose
