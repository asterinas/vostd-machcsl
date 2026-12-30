import M0.Runtime.Kspace.Table.DirectMap.Enter.Proof

/-! A same-level request reaches the guarded PTE lookup. A smaller request
takes the descent branch. Neither path has yet read or changed a PTE. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Enter
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Pool.Transfer
open PadIntegral (Read)
open Cursor.Dfs.Start (Depth)
open Iris

set_option maxRecDepth 65536
set_option maxHeartbeats 2100000

variable {s t u : State} {d : Nat} {a limit pa : PAddr} {l : Depth} {page live : Page} {guard : Depth} {m n : Memory}

open Iris.BI Iris.ProofMode

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (bank : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K)
include hc bank access

theorem runFor (h : ReadyFor s d limit pa page live guard) :
    ∃ t, Binary.path phys K cpu cfg entry (s.own cpu) rows (targetFor live page) (t.own cpu) ∧
      PostFor s t d limit pa page live guard := by
  have beginPath := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (enterRunFor h)
  have dyn := Buddy.shiftAt cpu hc access shiftPC 11 13 11 shift (s := stagedFor s d limit pa page guard)
    (v := page.word) (by exact page.stride)
  have finishPath := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (finishRunFor h)
  exact ⟨_,(beginPath.append dyn).append finishPath,postFor h⟩

theorem validFor (h : ReadyFor s d limit pa page live guard) :
    (contractFor (GF := GF) cpu s d limit pa page live guard).Valid phys K cpu cfg := by
  obtain ⟨t,path,out⟩ := runFor cpu hc bank access h
  unfold Binary.Contract.Valid
  dsimp only [contractFor]
  apply path.consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact out

theorem runAt (h : ReadyAt s a d limit pa page) :
    ∃ t, Binary.path phys K cpu cfg entry (s.own cpu) rows (target limit page) (t.own cpu) ∧
      PostAt s t a d limit pa page := by
  obtain ⟨t,path,out⟩ := runFor cpu hc bank access h.toReadyFor
  exact ⟨t,path,out.initial h⟩

theorem validAt (h : ReadyAt s a d limit pa page) :
    (contractAt (GF := GF) cpu s a d limit pa page).Valid phys K cpu cfg := by
  obtain ⟨t,path,out⟩ := runAt cpu hc bank access h
  unfold Binary.Contract.Valid
  dsimp only [contractAt]
  apply path.consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact out

theorem run (h : Ready s a d limit pa) :
    ∃ t, Binary.path phys K cpu cfg entry (s.own cpu) rows exitPC (t.own cpu) ∧
      Post s t a d limit pa := by
  rw [← target_same limit]
  exact runAt cpu hc bank access h

theorem valid (h : Ready s a d limit pa) :
    (contract (GF := GF) cpu s a d limit pa).Valid phys K cpu cfg := by
  have proof := validAt cpu hc bank access h
  unfold Binary.Contract.Valid at proof ⊢
  dsimp only [contract,contractAt] at proof ⊢
  rw [target_same] at proof
  exact proof

end M0.Runtime.Kspace.Table.DirectMap.Enter
