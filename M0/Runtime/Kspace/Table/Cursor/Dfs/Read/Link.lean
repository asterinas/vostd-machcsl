import M0.Runtime.Kspace.Table.Cursor.Dfs.Read.Proof

/-! Use the same executable path for root and child pages. A skipped
leaf and an invalid entry reach the same induction point. -/
namespace M0.Runtime.Kspace.Table.Cursor.Dfs.Read
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow Iris

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

open Iris.BI Iris.ProofMode
variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {K : IProp GF} {cfg : MConf} {bank : RamBank} {s : State} {a : PAddr} {i : Nat}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (access : Mapped.Access cpu cfg K)
    (ram : bank.Within machine.ram)
include hc access ram

theorem run (h : Ready bank s a i) (f : Bytes) :
    ∃ t, Binary.path phys K cpu cfg entry iprop(s.own cpu ∗ block a 4096 f)
      rows (exitPC (Enter.selected f i)) iprop(t.own cpu ∗ block a 4096 f) ∧
      Post s t (Enter.selected f i) := by
  have load := loadRun h f
  unfold exitPC
  by_cases stop : Enter.selected f i &&& 1 = 0
  · rw [ite_eq_left stop] at load ⊢
    exact ⟨_,Replay.Program.embedTransition (Enter.lendPath cpu hc access ram load)
      (List.subset_append_left ..),testedPost s _⟩
  rw [ite_eq_right stop] at load ⊢
  have steps := Early.run_chain load (flagsRun bank s a f (Enter.selected f i))
  have path := Enter.lendPath cpu hc access ram steps
  rw [show code (Read.load ++ flags) = rows by simp only [rows,code,List.map_append]] at path
  exact ⟨_,path,checkedPost s _⟩

theorem empty (h : Ready bank s a i) :
    ∃ t, Binary.path phys K cpu cfg entry iprop(s.own cpu ∗ block a 4096 (fun _ => 0))
      rows skipPC iprop(t.own cpu ∗ block a 4096 (fun _ => 0)) ∧ Post s t 0 := by
  have read := run cpu hc access ram h (fun _ => 0)
  rw [Enter.selectedZero] at read
  exact read

theorem valid (h : Ready bank s a i) (f : Bytes) :
    (contract (GF := GF) cpu s a i f).Valid phys K cpu cfg := by
  obtain ⟨t,path,out⟩ := run cpu hc access ram h f
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply path.consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact out

end M0.Runtime.Kspace.Table.Cursor.Dfs.Read
