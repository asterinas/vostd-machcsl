import M0.Runtime.Kspace.Table.DirectMap.Candidate

/-! Combine a successful probe with the optional failed first probe.
The instruction footprint includes the shared loop body just once. -/
namespace M0.Runtime.Kspace.Table.DirectMap
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Pool.Transfer
open PadIntegral (Read)
open Iris
open Cursor.Dfs.Start (Depth)

set_option maxRecDepth 32768
set_option maxHeartbeats 2100000

variable {s t u : State} {d : Nat} {v w x y limit : PAddr} {l : Depth}

theorem firstFits (range : Cursor.Range limit) : limit.ult (first limit).word = false := by
  have size := fits range
  have bound := range.high
  rw [Bool.eq_false_iff,Ne,BitVec.ult_iff_toNat_lt,Depth.word,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]
  omega

theorem retry (narrow : Cursor.wide limit ≠ true) : limit.ult Depth.fourth.word = true := by
  simp only [Ne,Cursor.wide,decide_eq_true_eq] at narrow
  rw [BitVec.ult_iff_toNat_lt]
  exact Nat.lt_of_not_ge narrow

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K)
include hc image access

theorem accepted (h : Candidate s d limit (first limit))
    (room : Cursor.Room d) (range : Cursor.Range limit) :
    ∃ t, Binary.path phys K cpu cfg levelPC (s.own cpu) (probe ++ code align)
      advancePC (t.own cpu) ∧ Invoke.Ready t d limit (first limit) ∧ t.mem = s.mem := by
  have test := probePath cpu hc image access h.level h.stride h.size (firstFits range)
  have ok := preserved h false
  have last := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (alignRun ok rfl)
  exact ⟨_,test.append last,readyToMap ok rfl room range rfl,rfl⟩

theorem select (h : Begin s d limit) (room : Cursor.Room d) (range : Cursor.Range limit) :
    ∃ t, Binary.path phys K cpu cfg choosePC (s.own cpu) selectRows
      advancePC (t.own cpu) ∧ Invoke.Ready t d limit (first limit) ∧ t.mem = s.mem := by
  have init := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (chooseRun h)
  have upper := chosen h
  by_cases wide : Cursor.wide limit = true
  · have chosen4 : Candidate (choice s) d limit (first limit) := by
      rw [first,ite_eq_left wide]
      exact upper
    obtain ⟨t,path,out,same⟩ := accepted cpu hc image access chosen4 room range
    refine ⟨t,Replay.Program.embedTransition (init.append path) ?_,out,same⟩
    intro i hi
    simp only [selectRows,List.mem_append] at hi ⊢
    grind only
  have short := probePath cpu hc image access upper.level upper.stride upper.size (retry wide)
  have lower := preserved upper true
  have step := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (decrease lower)
  have chosen3 := lowered lower
  rw [show Depth.third = first limit by rw [first,ite_eq_right wide]] at chosen3
  obtain ⟨t,path,out,same⟩ := accepted cpu hc image access chosen3 room range
  refine ⟨t,Replay.Program.embedTransition (((init.append short).append step).append path) ?_,out,same⟩
  intro i hi
  simp only [selectRows,List.mem_append] at hi ⊢
  grind only

end M0.Runtime.Kspace.Table.DirectMap
