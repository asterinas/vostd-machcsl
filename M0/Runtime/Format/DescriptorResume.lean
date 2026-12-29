import M0.Runtime.Format.Resume
import M0.Runtime.Format.Unlock.Link
import M0.Runtime.Metadata.Borrow.First
import M0.Runtime.Metadata.Borrow.Captured.Extensions
import M0.Runtime.Metadata.Mark.Resume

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
  extensions : Borrow.Captured.Extensions s.mem
  s0 : s.regs.get 8 = KA.earlyInfo
  early : Mark.Table (M0.Regions.Normalize.layoutFor b).regions s.mem
  saved : Caller.Held s.mem

variable {b : BootConfig} {r q : RegMap} {xs ys : Bytes} {m rest : Memory}

private theorem callerAfterUnlock (post : EarlyBootPost b r xs m)
    (keep : ∀ j, 0x3d80 ≤ j → ys j = xs j) (released : Unlock.Post b ys m q rest) :
    Caller.Held (frame q ys rest).mem := by
  apply post.saved.transport
  intro a v old lo hi
  apply released.writes.keep _ (.inr (Nat.le_trans hi (by decide +kernel)))
  have cover (vs : Bytes) : (Span.mk initStackPA initStackSize vs).covers a 8 =
      (Span.mk initStackPA initStackSize xs).covers a 8 := rfl
  by_cases hit : (Span.mk initStackPA initStackSize xs).covers a 8 = true
  · have word := (Allocation.head_word (m := m) hit).mp old
    apply (Allocation.head_word (m := m) ((cover ys).trans hit)).mpr
    refine Eq.trans (Allocation.read_ext ys xs _ 8 ?_) word
    intro j _
    have start : initStackPA.toNat + 0x3d80 ≤ Caller.first.toNat := by decide +kernel
    apply keep
    simp only [Span.offset]
    omega
  exact (Allocation.cons_word (s := ⟨initStackPA,initStackSize,ys⟩) hit).mpr
    ((Allocation.cons_word (s := ⟨initStackPA,initStackSize,xs⟩) hit).mp old)

theorem DescriptorReady.afterUnlock (post : EarlyBootPost b r xs m)
    (keep : ∀ j, 0x3d80 ≤ j → ys j = xs j) (released : Unlock.Post b ys m q rest) :
    DescriptorReady b (frame q ys rest) :=
  ⟨afterRelease post.report keep (post.separated ys) released,released.gp,
    post.cells.release released,post.preemptAtResume released,post.payloadAtResume released,
    Borrow.Captured.Extensions.atResume post released,
    released.s0.trans ((Allocation.read_ext ys xs 0x3de0 8
      (fun j _ => keep _ (by omega))).trans post.s0),Mark.Table.atResume post released,
    callerAfterUnlock post keep released⟩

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
