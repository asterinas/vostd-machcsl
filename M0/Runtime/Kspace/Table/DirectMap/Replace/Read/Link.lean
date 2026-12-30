import M0.Runtime.Kspace.Table.DirectMap.Replace.Read.Proof

/-! Link the cursor and the page read without identifying stack and
direct-map regions. The mapping token is supplied by the caller. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Replace.Read
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris

set_option maxRecDepth 32768
set_option maxHeartbeats 1600000

variable {s t u : State} {bank : RamBank} {a base pte va : PAddr} {l : Page} {i : Nat}

open Iris.BI Iris.ProofMode

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K)
    (ram : bank.Within machine.ram)
include hc image access ram

theorem runAt (h : Ready s a l base va) (region : Memset.Region bank a 4096) (f : Bytes)
    (bits : Check.shiftedLevel l va &&& 511 = Table.Enter.ord i) (small : i < 512) :
    ∃ t, Binary.path phys K cpu cfg entry iprop(s.own cpu ∗ block a 4096 f)
      rows exitPC iprop(t.own cpu ∗ block a 4096 f) ∧
      Post s t l (Table.Enter.selected f i) base va i := by
  have start := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (prepareRunAt h bits small)
  have read := Table.Enter.lendPath cpu hc access ram
    (loadRunAt (s := prepared s a l base va i) f region rfl small)
  rw [rows,sites,code,List.map_append]
  exact ⟨_,(start.frame _).append read,post _ _ _ _ _ va i⟩

theorem validAt (h : Ready s a l base va) (region : Memset.Region bank a 4096) (f : Bytes)
    (bits : Check.shiftedLevel l va &&& 511 = Table.Enter.ord i) (small : i < 512) :
    (contract (GF := GF) cpu s a l f base va i).Valid phys K cpu cfg := by
  obtain ⟨t,path,post⟩ := runAt cpu hc image access ram h region f bits small
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply path.consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact post

end M0.Runtime.Kspace.Table.DirectMap.Replace.Read
