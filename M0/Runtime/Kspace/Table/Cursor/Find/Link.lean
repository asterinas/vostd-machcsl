import M0.Runtime.Kspace.Table.Cursor.Find.Proof

/-! Connect the level split and optional direct-map read. The narrow
route requires a valid nonleaf pointer, while locking the root does
not inspect any PTE. -/
namespace M0.Runtime.Kspace.Table.Cursor.Find
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator

set_option maxRecDepth 65536
set_option maxHeartbeats 2100000

variable {s : State} {bank : RamBank} {root limit first : PAddr} {f : Bytes}

open Iris Iris.BI Iris.ProofMode

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K)

include hc image access

theorem stay (h : Ready s root limit) (big : wide limit = true) :
    Binary.path phys K cpu cfg entry (s.own cpu) rows exitPC ((stayed s).own cpu) := by
  have top := testRun h
  rw [ite_eq_left big] at top
  apply Replay.Program.embedTransition
    (Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (Early.run_chain top (stayRun h)))
  intro z hit
  simp only [rows,sites,code,List.map_append,List.mem_append] at hit ⊢
  grind only

/-- Read and decode the one root slot shared by both endpoints.
The next level test either finishes the lookup or descends again. -/
theorem shared {i : Nat} {stop : Bool} (ram : bank.Within machine.ram)
    (h : Shared s root i stop) (lookup : Lookup bank root first f i) :
    Binary.path phys K cpu cfg entry iprop(s.own cpu ∗ block root 4096 f)
      rows (nextPC stop) iprop((found s root first i f).own cpu ∗ block root 4096 f) := by
  have top := testAt h.top h.down
  rw [ite_eq_right (by decide : false ≠ true)] at top
  have pre := Early.run_pathWith image cpu cfg hc access _ _ _ _ _
    (Early.run_chain top (locateRun h))
  have read := Enter.lendPath cpu hc access ram (readRun h lookup)
  have after := Early.run_pathWith image cpu cfg hc access _ _ _ _ _
    (Early.run_chain (checkRun h lookup) (childRun h lookup))
  refine Replay.Program.embedTransition (((pre.frame _).append read).append (after.frame _)) ?_
  intro z hit
  simp only [rows,sites,descend,code,List.map_append,List.mem_append] at hit ⊢
  grind only

theorem run (ram : bank.Within machine.ram) (h : Ready s root limit)
    (lookup : Lookup bank root first f) :
    ∃ t, Binary.path phys K cpu cfg entry iprop(s.own cpu ∗ block root 4096 f)
      rows exitPC iprop(t.own cpu ∗ block root 4096 f) ∧ Post s t root limit first := by
  cases split : wide limit with
  | true => exact ⟨_,(stay cpu hc image access h split).frame _,stays h split first⟩
  | false =>
    have path := shared cpu hc image access ram (h.shared split) lookup
    simp only [nextPC,ite_true] at path
    exact ⟨found s root first 256 f,path,
      by rw [chosen,split]; rfl,kept s root first 256 f,rfl⟩

theorem valid (ram : bank.Within machine.ram) (h : Ready s root limit)
    (lookup : Lookup bank root first f) :
    (contract (GF := GF) cpu s root limit first f).Valid phys K cpu cfg := by
  obtain ⟨t,path,out⟩ := run cpu hc image access ram h lookup
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply path.consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact out

end M0.Runtime.Kspace.Table.Cursor.Find
