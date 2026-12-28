import M0.Runtime.Format.Resume
import M0.Runtime.Format.Unlock.Link
import M0.Runtime.Metadata.Borrow.First
import M0.Runtime.Metadata.Borrow.Publish.Available

/-! Re-enter frame metadata initialization after the logger returns.
All premises refer to the early boot report and the formatter's local
result. The next stage needs only the current machine state. -/
namespace M0.Runtime.Format.Console
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Early M0.Mapped Metadata
open Node (frame)

set_option maxRecDepth 65536
set_option maxHeartbeats 3200000

structure DescriptorReady (b : BootConfig) (s : State) : Prop where
  resume : Descriptor.Resume b s
  gp : bootGP s.regs
  cells : Borrow.FirstCells s.mem
  read : Allocation.Has s.mem Borrow.preemptPA 4
  payload : Allocation.Has s.mem (Borrow.Acquire.tagPA+8) 8

variable {b : BootConfig} {r q : RegMap} {xs ys : Bytes} {m rest : Memory}

theorem DescriptorReady.afterUnlock (post : EarlyBootPost b r xs m)
    (keep : ∀ j, 0x3d80 ≤ j → ys j = xs j) (released : Unlock.Post b ys m q rest) :
    DescriptorReady b (frame q ys rest) :=
  ⟨afterRelease post.report keep (post.separated ys) released,released.gp,
    post.cells.release released,post.preemptAtResume released,post.payloadAtResume released⟩

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

theorem unlockDescriptors (cpu : CPU) {cfg : MConf} (hc : Config (GF := GF) cfg)
    (post : EarlyBootPost b r xs m) (ret : Returned r q FrameMeta.logSP)
    (gp : q.get 3 = r.get 3) (keep : ∀ j, 0x3d80 ≤ j → ys j = xs j) :
    path (GF := GF) cpu cfg loggedPC ((frame q ys m).own cpu)
      (Early.code Unlock.sites) FrameMeta.resumePC
      iprop(⌜Unlock.Post b ys m (Unlock.regs q ys) (Unlock.release m) ∧
        DescriptorReady b (frame (Unlock.regs q ys) ys (Unlock.release m))⌝ ∗
        (frame (Unlock.regs q ys) ys (Unlock.release m)).own cpu) := by
  obtain ⟨serial,ra⟩ := beforeRelease post.report keep
  obtain ⟨_,_,g,port,disabled,limit,_⟩ := post.report.arguments
  have run : path (GF := GF) cpu cfg loggedPC ((frame q ys m).own cpu)
      (Early.code Unlock.sites) FrameMeta.resumePC
      iprop(⌜Unlock.Post b ys m (Unlock.regs q ys) (Unlock.release m)⌝ ∗
        (frame (Unlock.regs q ys) ys (Unlock.release m)).own cpu) :=
    Unlock.valid cpu hc imageWithin ret.stack (gp.trans g)
      ((ret.savedRegs 8 (by decide)).trans port) ((ret.savedRegs 9 (by decide)).trans disabled)
      ((ret.savedRegs 18 (by decide)).trans limit) ret.status (post.separated ys) serial ra
  apply run.consequence .rfl
  iintro ⟨%released,Hs⟩
  iframe Hs
  ipureintro
  exact ⟨released,DescriptorReady.afterUnlock post keep released⟩

end M0.Runtime.Format.Console
