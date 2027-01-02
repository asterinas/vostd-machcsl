import M0.Runtime.Kspace.Table.Largest.Next.Proof

/-! The function returns a map request with the actual maximal width,
including the 4 KiB fallback for independently aligned endpoints. -/
namespace M0.Runtime.Kspace.Table.Largest.Next
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open DirectMap
open Report (Word)
open Pool.Transfer
open PadIntegral (Read)

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

variable {s t u v : State} {pa va n : PAddr} {d o : Nat}

open Iris Iris.BI Iris.ProofMode
variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K)
include hc image access

theorem runAt {site : Site} (h : ReadyAt site s d pa va n) :
    ∃ t, Binary.path phys K cpu cfg (entryAt site) (s.own cpu) (rowsAt site) exitPC (t.own cpu) ∧
      PostAt site.mapper s t d pa va n := by
  have read := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (initialAt h)
  obtain ⟨u,test,ready,same,gp,bounds⟩ := Choose.runAt cpu hc image access (prepareAt h) h.nonzero h.fit
  obtain ⟨t,call,post⟩ := Invoke.Next.runAt cpu hc image access ready
  exact ⟨t,read.append (test.append call),⟨u,ready,post,same,gp⟩,rootKept (s := loadedAt site s pa va n) post bounds⟩

theorem validAt {site : Site} (h : ReadyAt site s d pa va n) :
    (contractAt (GF := GF) cpu site s d pa va n).Valid phys K cpu cfg := by
  obtain ⟨t,path,out⟩ := runAt cpu hc image access h
  unfold Binary.Contract.Valid
  dsimp only [contractAt]
  apply path.consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact out

theorem run (h : Ready s d pa va n) :
    ∃ t, Binary.path phys K cpu cfg entry (s.own cpu) rows exitPC (t.own cpu) ∧
      Post s t d pa va n :=
  runAt cpu hc image access h

theorem valid (h : Ready s d pa va n) :
    (contract (GF := GF) cpu s d pa va n).Valid phys K cpu cfg :=
  validAt cpu hc image access h

end M0.Runtime.Kspace.Table.Largest.Next
