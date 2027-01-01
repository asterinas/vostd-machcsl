import M0.Runtime.Kspace.Table.Cursor.Child.Take
import M0.Runtime.Kspace.Table.Cursor.Lock.Held

/-! Retain the locked descriptor across the liveness test. The saved
guard is at SP + 128, above the pending entry at SP + 64. -/
namespace M0.Runtime.Kspace.Table.Cursor.Child
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

variable {b : BootConfig} {bank : RamBank} {s t u v : State} {a lo hi source limit : PAddr}
    {d i : Nat} {x : BitVec 32} {stop : Bool}

structure Missing (b : BootConfig) (s : State) (a limit : PAddr) (x : BitVec 32) (d : Nat)
    (source lo hi : PAddr) (i : Nat) : Prop extends Lock.ReadyAt b s a limit x d source lo hi where
  index : s.regs.get 18 = Enter.ord i
  bound : i < 512
  depthReg : s.regs.get 27 = 2
  count : Word s.mem (Slot.pa b a 0) 2 0

def protectedNode (t : State) (a : PAddr) (d : Nat) : State :=
  let q := (t.set 22 (Slot.va a 0)).set 20 2
  ⟨q.regs,put (physical (New.sp d + 128)) 8 (Slot.va a 0) t.mem⟩

structure Guarded (b : BootConfig) (s t : State) (a limit : PAddr) (x : BitVec 32) (d : Nat)
    (source lo hi : PAddr) (i : Nat) : Prop where
  lock : Lock.Held b t.mem a limit
  stack : t.regs.get 2 = New.sp d
  index : t.regs.get 18 = Enter.ord i
  slotPtr : t.regs.get 22 = Slot.va a 0
  saved : PadIntegral.Read imageBank t.mem (New.sp d + 128) 8 (Slot.va a 0)
  locals : New.FrameArgs t.mem d source hi
  space : Walk.StackSpace t.mem
  count : Word t.mem (Slot.pa b a 0) 2 0
  edits : ∃ m, Writes s.mem m (Lock.field b a) 4 ∧ Writes m t.mem (physical (New.sp d + 128)) 8
  kept : ∀ k : BitVec 5, k ∈ [3,8,9,18,19,21,23,24,25,26,27] → t.regs.get k = s.regs.get k
  depth : t.regs.get 20 = 2

structure GuardedAt (b : BootConfig) (s t : State) (a : PAddr) (l : BitVec 8) (rank : PAddr) (d : Nat)
    (source hi : PAddr) (i : Nat) : Prop where
  lock : Lock.HeldAt b t.mem a l
  stack : t.regs.get 2 = New.sp d
  index : t.regs.get 18 = Enter.ord i
  slotPtr : t.regs.get 22 = Slot.va a 0
  saved : PadIntegral.Read imageBank t.mem (New.sp d + 128) 8 (Slot.va a 0)
  locals : New.FrameArgs t.mem d source hi
  space : Walk.StackSpace t.mem
  count : Word t.mem (Slot.pa b a 0) 2 0
  edits : ∃ m, (m = s.mem ∨ Writes s.mem m (Lock.field b a) 4) ∧ Writes m t.mem (physical (New.sp d + 128)) 8
  kept : ∀ k : BitVec 5, k ∈ [3,8,9,18,19,21,23,24,25,26,27] → t.regs.get k = s.regs.get k
  depth : t.regs.get 20 = rank

theorem Guarded.toAt (h : Guarded b s t a limit x d source lo hi i) :
    GuardedAt b s t a (Lock.byteLevel limit) 2 d source hi i := by
  obtain ⟨_,take,save⟩ := h.edits
  exact ⟨h.lock.toHeldAt,h.stack,h.index,h.slotPtr,h.saved,h.locals,h.space,h.count,
    ⟨_,.inr take,save⟩,h.kept,h.depth⟩

variable (h : Missing b s a limit x d source lo hi i) (out : Acquired b s t a x d source)
include h out

theorem saveRun :
    Early.run returnPC t (keep ++ save) imageBank = some (alivePC,protectedNode t a d) := by
  have room := h.toReadyAt.layout.slot 128
  have ptr : t.regs.get 2 = New.sp d := (out.keeps 2 (by decide)).trans h.stack
  have dep : t.regs.get 27 = 2 := (out.keeps 27 (by decide)).trans h.depthReg
  apply Instruction.link (ops := rv_ops% (keep ++ save)) (by kernel_rfl)
  erw [PadIntegral.move (Slot.va a 0) (by exact out.frame),PadIntegral.move 2 (by exact dep),
    Segment.store (op := .sd) (va := New.sp d + 128) room.1.1
      (out.writes.has (h.space room.1.2)) (Slot.va a 0) (by exact congrArg (· + 128) ptr)]
  rfl

theorem protect (p : Plan b) :
    Guarded b s (protectedNode t a d) a limit x d source lo hi i := by
  have room := h.toReadyAt.layout.slot 128
  have first := out.writes
  have store : Writes t.mem (protectedNode t a d).mem (physical (New.sp d + 128)) 8 :=
    Writes.store t.mem _ _ _
  have below := h.toReadyAt.saved
  have high := h.frame.afterDataAt p 0 (by decide)
  have lock := store.keep out.word (.inl (Nat.le_trans below (Lock.high p h.frame)))
  have saved := same (first.has (h.space room.1.2)) (Slot.va a 0)
  refine ⟨h.toReadyAt.held p first store lock,(out.keeps 2 (by decide)).trans h.stack,
    (out.keeps 18 (by decide)).trans h.index,rfl,⟨room.1.1,saved⟩,
    Lock.keepLocals h.toReadyAt p first store,fun ok => store.has (first.has (h.space ok)),
    store.keep (first.keep h.count (.inr (by rw [Lock.fieldAt p h.frame]; omega)))
      (.inl (Nat.le_trans below (Nat.le_trans Dfs.Root.stackBelow high))),
    ⟨_,first,store⟩,?_,rfl⟩
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with h|h|h|h|h|h|h|h|h|h|h <;> subst k <;> exact out.keeps _ (by decide)

end M0.Runtime.Kspace.Table.Cursor.Child
