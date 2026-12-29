import M0.Runtime.FrameAllocator.FirstLog.Proof
import M0.Runtime.FrameAllocator.Submit.Link
import M0.Runtime.FrameAllocator.WriteLog.Enter

namespace M0.Runtime.FrameAllocator.FirstLog
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow Pools Iris Iris.BI Iris.ProofMode

set_option maxHeartbeats 1800000
set_option maxRecDepth 65536

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cfg : MConf} {K : IProp GF}
    {b : BootConfig} {c : Cursors} {img : Image} {s u : State} {r : FreeRAM}

theorem valid (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K) (p : Plan b) (supply : Captured.Supply b c r)
    (start : Begin.Post b c u s) (h : Context img s.mem) :
    (contract (GF := GF) cpu b c img s).Valid phys K cpu cfg := by
  obtain ⟨q,path,iter⟩ := Submit.path cpu hc bank access p supply start h.globals
  obtain ⟨v,record,call⟩ := WriteLog.enter cpu hc bank access iter.globals iter.ready
  unfold Binary.Contract.Valid
  dsimp only [contract]
  rw [rows,List.append_assoc]
  apply Binary.path.consequence (path.append call) .rfl
  iintro ⟨%t,%enter,Ht⟩
  iexists t
  iframe Ht
  ipureintro
  exact ready h iter record enter

end M0.Runtime.FrameAllocator.FirstLog
