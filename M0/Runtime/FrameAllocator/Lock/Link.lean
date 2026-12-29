import M0.Runtime.FrameAllocator.Lock.Proof
import M0.Runtime.Atomic

/-! Reuse the atomic-OR lock rule with the frame allocator's own lock
address. The first insertion can still read all four empty fields of
every order and the overall byte count. -/
namespace M0.Runtime.FrameAllocator.Lock
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 1450000

variable {s t : State} {lo bytes : PAddr} {first : Bool}

theorem initial (post : Choose.Post s t true lo bytes) (zero : Buddy.Clear s.mem) :
    Ready t true lo bytes :=
  ⟨post.loop,post.index,by rw [post.mem]; exact zero (by decide +kernel)⟩

theorem again (post : Choose.Post s t false lo bytes) (lock : Report.Word s.mem buddyLockPA 4 1) :
    Ready t false lo bytes :=
  ⟨post.loop,post.index,by rw [post.mem]; exact lock⟩

theorem Post.empty (h : Post s t true lo bytes) (zero : Buddy.Clear s.mem) : Buddy.Empty t.mem :=
  zero.locked h.writes

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K)

include hc bank access

theorem path (h : Ready s first lo bytes) :
    ∃ t, Binary.path phys K cpu cfg entry (s.own cpu) rows exitPC (t.own cpu) ∧
      Post s t first lo bytes := by
  cases first
  · have step := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (checkRun h)
    refine ⟨_,Replay.Program.embedTransition step ?_,bypassPost h⟩
    intro r hit
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hit))
  have step := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (checkRun h)
  have off : Binary.path phys K cpu cfg csrPC ((checked s true).own cpu) csrRows
      amoPC ((disabled s).own cpu) :=
    M0.Runtime.Atomic.statusBranchWith cpu hc access (checked s true) csrPC 10 .BEQ 14
      csrRows[0].2 csrRows[1].2 csrRows[2].2
  have take := M0.Runtime.Atomic.lockValidWith cpu hc access Buddy.lock amoPC amo 13 22 20
  have heldLock := M0.Runtime.Atomic.Update.liftWith take (acquired h)
  have finish := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (afterRun s)
  exact ⟨_,((step.append off).append heldLock).append finish,acquiredPost h⟩

theorem valid (h : Ready s first lo bytes) :
    (contract cpu s first lo bytes).Valid phys K cpu cfg := by
  obtain ⟨t,run,post⟩ := path cpu hc bank access h
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply run.consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact post

end M0.Runtime.FrameAllocator.Lock
