import M0.Runtime.Kspace.Table.DirectMap.Vacancy.Proof

/-! The page lent to the PTE load is returned byte for byte.
The valid bit is checked against the actual selected slot. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Vacancy
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 2100000

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF} {bank : RamBank}
    {s : State} {a sp guard : PAddr} {i : Nat} {f : Bytes}
    (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K)
    (covered : bank.Within machine.ram)
include hc image access covered

theorem run (h : Ready s a sp guard i) (region : Memset.Region bank a 4096)
    (empty : Table.Enter.selected f i &&& 1 = 0) :
    ∃ t, Binary.path phys K cpu cfg entry iprop(s.own cpu ∗ block a 4096 f)
      rows exitPC iprop(t.own cpu ∗ block a 4096 f) ∧
      Post s t sp guard i (Table.Enter.selected f i) := by
  have read := Table.Enter.lendPath cpu hc access covered (fetchRun h region f)
  have call := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (invokeRun h empty)
  exact ⟨_,read.append (call.frame _),post h _⟩

theorem valid (h : Ready s a sp guard i) (region : Memset.Region bank a 4096)
    (empty : Table.Enter.selected f i &&& 1 = 0) :
    (contract (GF := GF) cpu s a sp guard i f).Valid phys K cpu cfg := by
  obtain ⟨t,path,out⟩ := run cpu hc image access covered h region empty
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply path.consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact out

end M0.Runtime.Kspace.Table.DirectMap.Vacancy
