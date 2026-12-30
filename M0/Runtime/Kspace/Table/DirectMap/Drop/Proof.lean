import M0.Runtime.Kspace.Table.DirectMap.Drop.Take

/-! The tail call restores the incoming link and stack pointer before
passing the original descriptor and range to dfs_release_lock. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Drop
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Cursor.New
open PadIntegral (Read)
open Iris

set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {s t u : State} {a limit ra : PAddr} {d i : Nat} {m n : Memory}

def shifted (s : State) (d : Nat) (a limit : PAddr) :=
  (prepared s d a limit).set 11 (Cursor.Lock.alignedMask limit)

def result (s : State) (d : Nat) (a limit : PAddr) :=
  let t := ((shifted s d a limit).set 11 (Cursor.Lock.subtreeBase limit)).set 10 (Slot.va a 0)
  ((t.set 1 (s.regs.get 1)).set 2 (Stack.addr d)).set 6 (PcRel.upper tailPC exitPC)

theorem restoreRun (h : Ready s d a limit) :
    Early.run restorePC (shifted s d a limit) restore imageBank =
      some (exitPC,result s d a limit) := by
  have savedAt : Stack.addr d + (-16) + 8 = saved d := by rw [saved,BitVec.add_assoc]; rfl
  have back : Stack.addr d + (-16) + 16 = Stack.addr d := by
    rw [BitVec.add_assoc,show (-16 : PAddr) + 16 = 0#64 by decide,BitVec.add_zero]
  apply Instruction.link (ops := rv_ops% restore) (by kernel_rfl)
  erw [Segment.mask (Cursor.Lock.subtreeBase limit) (by exact (Cursor.Lock.legalShift limit).2),
    PadIntegral.move (Slot.va a 0),PadIntegral.load (op := .ld) (x := s.regs.get 1)
      (savedLink h) (by exact savedAt),PadIntegral.adjust (Stack.addr d) (by exact back),
    PadIntegral.core 6 (PcRel.upper tailPC exitPC)]
  kernel_rfl

theorem post (h : Ready s d a limit) :
    Post s (result s d a limit) d a limit (s.regs.get 1) := by
  obtain ⟨_,obj⟩ := h.object
  have edits := stackEdits h.room h.depth s limit
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,emptyTags h.room (afterSpill h.room h.depth obj),
    fun ok => edits.has (h.space ok)⟩,?_,edits,_,spillWrites s d,tagWrites _ _ limit⟩
  intro k other
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at other
  obtain ⟨a,b,c,e,f,g,h,i,j⟩ := other
  simp only [result,shifted,prepared,afterState,boundsLoaded,sized,loaded,cleared,initial,start,bounded,
    spilled,State.set,RegMap.get,RegMap.set,ite_eq_right a,ite_eq_right b,ite_eq_right c,
    ite_eq_right e,ite_eq_right f,ite_eq_right g,ite_eq_right h,ite_eq_right i,ite_eq_right j]

theorem Ready.called (h : Ready s d a limit) : Ready (Drop.called s d) d a limit :=
  ⟨h.room,h.depth,h.space,h.stack,h.object⟩

theorem Post.call (h : Post (called s d) t d a limit returnPC) : Post s t d a limit := by
  refine ⟨h.toArgs,?_,h.writes,h.edits⟩
  intro k hk
  rw [h.keeps k hk]
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
  simp only [called,State.set,RegMap.get,RegMap.set,ite_eq_right hk.1,
    ite_eq_right hk.2.2.2.1]

end M0.Runtime.Kspace.Table.DirectMap.Drop
