import M0.Runtime.Kspace.Record.Proof
import M0.Runtime.Kspace.Record.Preserve
import M0.Runtime.FrameAllocator.WriteLog.Link
import M0.Runtime.FrameAllocator.Release.Link

/-! Link both sides of the static formatter call to the same logging
and release contracts used by the allocator's range formatter. -/
namespace M0.Runtime.Kspace.Record
open MachCSL M0.Early M0.Mapped Allocation Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 1400000

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    {s t u : State} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (bank : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K)

include hc bank access

theorem path (h : Ready s) :
    ∃ r, Binary.path phys K cpu cfg entry (s.own cpu) rows KA.writeLog (r.own cpu) ∧
      Post s r := by
  obtain ⟨r,step,post⟩ := run h
  exact ⟨r,Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ step,post⟩

theorem valid (h : Ready s) : (contract (GF := GF) cpu s).Valid phys K cpu cfg := by
  obtain ⟨r,step,post⟩ := path cpu hc bank access h
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply Binary.path.consequence step .rfl
  iintro Hr
  iexists r
  iframe Hr
  ipureintro
  exact post

theorem enter (h : Ready s) (custom : Word s.mem (Logger.logPA+24) 1 0)
    (serial : Word s.mem Rust.serialPA 4 2) :
    (enterContract (GF := GF) cpu s).Valid phys K cpu cfg := by
  obtain ⟨r,step,post⟩ := path cpu hc bank access h
  have call := WriteLog.valid cpu hc bank access (post.ready h.space custom serial)
  unfold Binary.Contract.Valid at call ⊢
  dsimp only [WriteLog.contract,enterContract] at call ⊢
  apply Binary.path.consequence (step.append call) .rfl
  iintro ⟨%t,%log,Ht⟩
  iexists t
  iframe Ht
  ipureintro
  exact ⟨r,post,log⟩

theorem resume (h : Entered s t) (back : Release.Returned t u .kspace) :
    (resumeContract (GF := GF) cpu s u).Valid phys K cpu cfg := by
  obtain ⟨r,record,log⟩ := h
  have out := Release.valid cpu hc bank access (Release.ready record.ra log back)
  unfold Binary.Contract.Valid at out ⊢
  dsimp only [Release.contract,resumeContract,Segment.contract] at out ⊢
  apply Binary.path.consequence out .rfl
  iintro ⟨%v,%post,Hv⟩
  iexists v
  iframe Hv
  ipureintro
  exact ⟨r,record,Release.done log back post⟩

end M0.Runtime.Kspace.Record
