import M0.Runtime.Kspace.Table.Boot.Linear.Fill.DropProof

/-! Execute Cursor::drop, including both iterations of the lower
tag loop, using the original destructor instruction window. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear.Fill
open LeanRV64D MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap

set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {b : BootConfig} {s t z w v y : State} {a word : PAddr}
    {img : Image} {r : FreeRAM}

namespace Destructor
open DirectMap.Drop
open PadIntegral (Read)
open Report (Word)

variable {m n : Memory} {root limit : PAddr} {i : Nat}

theorem run [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K)
    (h : Ready s root limit) :
    ∃ t, Binary.path phys K cpu cfg Drop.entry (s.own cpu) Drop.rows Drop.exitPC (t.own cpu) ∧
      Post s t root limit := by
  have enter : Ready (Drop.called s d) root limit := ⟨⟨h.stack,h.space⟩,h.view⟩
  have callPath := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (callRun h.stack)
  have first := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (prepare enter rfl)
  have last := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (takeOriginal enter rfl)
  have scale := Buddy.shiftAt cpu hc access Drop.shiftPC 11 15 11 Drop.shift
    (s := readyToShift (Drop.called s d) root limit) (v := Cursor.Lock.alignedMask limit) rfl
  have back := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (restoreCaller enter)
  refine ⟨_,callPath.append ?_,post h⟩
  apply Replay.Program.embedTransition ((first.append last).append (scale.append back))
  intro row hit
  have parts : code (before ++ visits 2) = code before ++ code (visits 2) := by simp [code]
  simp only [parts,bodyRows,List.mem_append] at hit ⊢
  rcases hit with ((h | h) | h) | h
  · exact .inl (.inl (.inl h))
  · exact .inl (.inl (.inr (clearSites _ h)))
  · exact .inl (.inr h)
  · exact .inr h

end Destructor
end M0.Runtime.Kspace.Table.Boot.Linear.Fill
