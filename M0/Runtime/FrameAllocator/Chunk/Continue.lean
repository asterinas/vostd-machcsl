import M0.Code.Advance
import M0.Runtime.FrameAllocator.Chunk.Insert
import M0.Runtime.FrameAllocator.Split.Link
import M0.Runtime.FrameAllocator.PushChunk.Returned
import M0.Runtime.FrameAllocator.ReturnAdd.Spec
import M0.Runtime.FrameAllocator.Choose.Link

/-! Use the preserved s10 and s0 to resume the chunk splitter. The
machine either branches to the unlock epilogue or continues with
a shorter, page-aligned remainder and a held lock. -/
namespace M0.Runtime.FrameAllocator.Chunk
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Metadata Metadata.Borrow
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 1350000

def resumePC (lo bytes : PAddr) :=
  if rest lo bytes = 0 then ReturnAdd.entry else Choose.entry

structure Saved (r : RegMap) (m : Memory) : Prop where
  saved : Callee.Saved Add.sp r m
  ra : r.get 1 = Feed.returnPC
  stack : r.get 2 = Take.stack
  status : Word m (physical (Add.sp+16)) 8 0
  owner : Word m (physical (Add.sp+8)) 8 Buddy.base
  size : Has m buddySizePA 8

structure Resumed (s t : State) (lo bytes : PAddr) : Prop where
  loop : Split.Loop t false (following lo bytes) (rest lo bytes)
  mem : t.mem = s.mem
  progress : Progress lo bytes

variable {b : BootConfig} {s t u v : State} {r : RegMap} {lo bytes id total : PAddr}
    {first : Bool}

theorem Saved.initial (add : Add.Post s t lo bytes) (split : Split.Post t u lo bytes)
    (choose : Choose.Post u v true lo bytes)
    (ra : s.regs.get 1 = Feed.returnPC) (stack : s.regs.get 2 = Take.stack)
    (size : Has v.mem buddySizePA 8) : Saved s.regs v.mem := by
  rw [choose.mem] at size ⊢
  exact ⟨split.saved add,ra,stack,split.status,split.owner,size⟩

theorem Saved.invoke (old : Saved r s.mem) (call : Invoked s t first lo bytes) : Saved r t.mem :=
  ⟨old.saved.keep call.writes,old.ra,old.stack,call.writes.keep old.status (by decide +kernel),
    call.writes.keep old.owner (by decide +kernel),call.writes.has old.size⟩

theorem resumeRun (ptr : s.regs.get 26 = following lo bytes) (size : s.regs.get 8 = rest lo bytes) :
    Early.run Insert.returnPC s resume imageBank =
      some (resumePC lo bytes,s.set 11 (following lo bytes)) := by
  have cond : bcond .BEQ (s.regs.get 8) 0 = decide (rest lo bytes = 0) := by
    rw [size]
    by_cases eq : rest lo bytes = 0#64 <;> simp [bcond,eq]
  apply Instruction.link (ops :=
    [⟨returnPC,(rv_next% returnPC [1]),.core (.simple (.add 11 0 26))⟩,
     ⟨(rv_next% returnPC [1]),Choose.entry,.core (.simple (.branch .BEQ 8 0 0xb6))⟩]) (by kernel_rfl)
  erw [PadIntegral.move (following lo bytes) ptr,
    PadIntegral.branch (dest := ReturnAdd.entry) _ (by decide +kernel) (by exact cond) (by kernel_rfl)]
  simp only [decide_eq_true_eq]
  rfl

theorem afterRestore (call : Invoked s t first lo bytes)
    (push : PushChunk.Restored t u) :
    ∃ v, Early.run Insert.returnPC u resume imageBank = some (resumePC lo bytes,v) ∧
      Resumed u v lo bytes := by
  obtain ⟨_,_,go⟩ := call.trace
  have ptr := (push.regs 26 (by decide)).trans go.nextAt
  have len := (push.regs 8 (by decide)).trans go.saved.size
  refine ⟨_,resumeRun ptr len,⟨⟨push.sp,push.gp,len,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,rfl⟩,
    rfl,progress call.range⟩
  · exact (push.regs 9 (by decide)).trans go.saved.set
  · exact (push.regs 18 (by decide)).trans go.saved.sum
  · exact (push.regs 19 (by decide)).trans go.saved.flag
  · exact (push.regs 20 (by decide)).trans go.saved.one
  · exact (push.regs 21 (by decide)).trans go.saved.bias
  · exact (push.regs 22 (by decide)).trans go.saved.lock
  · exact (push.regs 23 (by decide)).trans go.saved.ones
  · exact (push.regs 24 (by decide)).trans go.saved.twos
  · exact (push.regs 25 (by decide)).trans go.saved.fours
  · exact (push.regs 27 (by decide)).trans go.saved.factor

theorem Resumed.again {img : Image} (h : Resumed s t lo bytes) (more : rest lo bytes ≠ 0)
    (ok : Buddy.ImageOK img) (ro : ReadOnly img s.mem) :
    Choose.Ready t false (following lo bytes) (rest lo bytes) :=
  Choose.ready h.loop (h.progress.more more) ok (by rw [h.mem]; exact ro)

theorem Resumed.finish (h : Resumed s t lo bytes) (live : Saved r s.mem)
    (held : Word s.mem buddyLockPA 4 1) (count : Word s.mem ReturnAdd.totalPA 8 total) :
    ReturnAdd.Ready r t total := by
  rw [← h.mem] at live held count
  exact ⟨h.loop.sp,h.loop.flag,h.loop.gp,live.saved,live.ra,live.stack,live.status,live.owner,
    held,live.size,count⟩

end M0.Runtime.FrameAllocator.Chunk
