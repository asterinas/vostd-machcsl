import M0.Runtime.Kspace.Table.DirectMap.Next.Proof

/-! Link all level choices to the next Cursor::new entry. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Next
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

variable {s : State} {d : Nat} {start : PAddr}
variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K)
include hc image access

theorem run (h : Ready s d start) :
    ∃ t, Binary.path phys K cpu cfg entry (s.own cpu) rows exitPC (t.own cpu) ∧
      Post s t d start := by
  refine ⟨_,?_,post h⟩
  have path := (execute h).path cpu hc image access
  rw [show code (prepare ++ (alternatives ++ setup)) = rows by kernel_rfl] at path
  exact path

theorem valid (h : Ready s d start) :
    (contract (GF := GF) cpu s d start).Valid phys K cpu cfg := by
  obtain ⟨t,path,out⟩ := run cpu hc image access h
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply path.consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact out

end M0.Runtime.Kspace.Table.DirectMap.Next
