import M0.Runtime.FrameAllocator.Chunk.Link
import M0.Runtime.FrameAllocator.Lock.Link
import M0.Runtime.FrameAllocator.Insert.Spec

/-! Compose the first and subsequent visits to the lock check with
the real insertion call. The call argument is the largest aligned
block that fits the current interval. -/
namespace M0.Runtime.FrameAllocator.Chunk
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow Iris
open Buddy (order)
open Report (Word)

set_option maxHeartbeats 1350000
set_option maxRecDepth 65536

def invokeRows := Lock.rows ++ rows

structure Invoked (s t : State) (first : Bool) (lo bytes : PAddr) : Prop where
  range : Buddy.Range lo bytes
  trace : ∃ v, Lock.Post s v first lo bytes ∧ Post v t lo bytes

variable {s u t : State} {first : Bool} {lo bytes : PAddr}

namespace Invoked

theorem ready (h : Invoked s t first lo bytes) :
    Insert.Ready t lo (order lo bytes) := by
  obtain ⟨_,_,call⟩ := h.trace
  exact ⟨call.ret,call.saved.sp,call.saved.gp,call.set,call.saved.arg,call.index,
    h.range.capacity,h.range.alignedChunk,call.space⟩

theorem writes (h : Invoked s t first lo bytes) : Writes s.mem t.mem buddyLockPA 4 := by
  obtain ⟨_,acquire,call⟩ := h.trace
  rw [call.mem]
  exact acquire.writes

theorem locked (h : Invoked s t first lo bytes) : Word t.mem buddyLockPA 4 1 := by
  obtain ⟨_,_,call⟩ := h.trace
  exact call.locked

theorem empty (h : Invoked s t true lo bytes) (clear : Buddy.Clear s.mem) : Buddy.Empty t.mem :=
  clear.locked h.writes

theorem untouched (h : Invoked s t false lo bytes) : t.mem = s.mem := by
  obtain ⟨_,acquire,call⟩ := h.trace
  exact call.mem.trans (acquire.bypass rfl)

end Invoked

theorem invoke [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K) (choose : Choose.Post s u first lo bytes)
    (range : Buddy.Range lo bytes) (space : Walk.StackSpace u.mem)
    (word : Word u.mem buddyLockPA 4 (if first then 0 else 1)) :
    ∃ t, Binary.path phys K cpu cfg Lock.entry (u.own cpu) invokeRows Insert.entry (t.own cpu) ∧
      Invoked u t first lo bytes := by
  obtain ⟨v,run,locked⟩ := Lock.path cpu hc bank access ⟨choose.loop,choose.index,word⟩
  have call := ready locked range space
  exact ⟨_,run.append (path cpu hc bank access call),range,v,locked,postOf call⟩

theorem sizeInvoke : invokeRows.length = 18 ∧ (invokeRows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.FrameAllocator.Chunk
