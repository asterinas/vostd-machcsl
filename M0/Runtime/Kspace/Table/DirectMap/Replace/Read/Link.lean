import M0.Runtime.Kspace.Table.DirectMap.Replace.Read.Proof

/-! Link the cursor and the page read without identifying stack and
direct-map regions. The mapping token is supplied by the caller. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Replace.Read
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Cursor.New.Pack (selected)

set_option maxRecDepth 32768
set_option maxHeartbeats 1600000

variable {s t u : State} {bank : RamBank} {a base limit pte : PAddr} {d : Nat}

open Iris.BI Iris.ProofMode

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K)
    (ram : bank.Within machine.ram)
include hc image access ram

theorem run (h : Ready s a limit d base) (region : Memset.Region bank a 4096) (f : Bytes) :
    ∃ t, Binary.path phys K cpu cfg entry iprop(s.own cpu ∗ block a 4096 f)
      rows exitPC iprop(t.own cpu ∗ block a 4096 f) ∧
      Post s t limit d (Table.Enter.selected f (Check.idx limit)) base := by
  have start := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (prepareRun h)
  have read := Table.Enter.lendPath cpu hc access ram
    (loadRun (s := prepared s a limit base) (limit := limit) f region rfl)
  rw [rows,sites,code,List.map_append]
  exact ⟨_,(start.frame _).append read,post _ _ _ _ _ _⟩

theorem valid (h : Ready s a limit d base) (region : Memset.Region bank a 4096)
    (f : Bytes) : (contract (GF := GF) cpu s a limit d f base).Valid phys K cpu cfg := by
  obtain ⟨t,path,post⟩ := run cpu hc image access ram h region f
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply path.consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact post

end M0.Runtime.Kspace.Table.DirectMap.Replace.Read
