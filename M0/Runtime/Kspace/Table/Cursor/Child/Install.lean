import M0.Runtime.Kspace.Table.Cursor.Child.Dispatch
import M0.Runtime.Kspace.Table.AllocEntry.Proof

/-! The live guard and the pending entry remain above the 96-byte
callee frame. The callee reads the level through the saved pointer. -/
namespace M0.Runtime.Kspace.Table.Cursor.Child
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

variable {b : BootConfig} {bank : RamBank} {s t u v : State} {a lo hi source limit : PAddr}
    {d i : Nat} {x : BitVec 32} {stop : Bool}

def depth (d : Nat) := d-336
def arg (d : Nat) := New.sp d + 64
def refPtr (d : Nat) := New.sp d + 128

structure Sent (b : BootConfig) (s t : State) (a limit : PAddr) (x : BitVec 32) (d : Nat)
    (source lo hi : PAddr) (i : Nat) : Prop where
  trace : ∃ u, Acquired b s u a x d source ∧ t = dispatched (protectedNode u a d) a d i source

structure SentAt (b : BootConfig) (s t : State) (a : PAddr) (l : BitVec 8)
    (rank : PAddr) (d : Nat) (source hi : PAddr) (i : Nat) : Prop where
  layout : New.Layout d
  trace : ∃ u, GuardedAt b s u a l rank d source hi i ∧ t = dispatched u a d i source

variable {l : BitVec 8} {rank : PAddr}

theorem SentAt.edits (out : SentAt b s t a l rank d source hi i) :
    ∃ m n, (m = s.mem ∨ Writes s.mem m (Lock.field b a) 4) ∧
      Writes m n (physical (refPtr d)) 8 ∧ Writes n t.mem (physical (arg d)) 24 := by
  obtain ⟨u,guard,rfl⟩ := out.trace
  obtain ⟨_,lock,save⟩ := guard.edits
  exact ⟨_,_,lock,save,footprint out.layout u i⟩

theorem SentAt.locked (out : SentAt b s t a l rank d source hi i) (p : Plan b) :
    Lock.HeldAt b t.mem a l ∧ Word t.mem (Slot.pa b a 0) 2 0 ∧
      New.FrameArgs t.mem d source hi ∧ Walk.StackSpace t.mem ∧
      PadIntegral.Read imageBank t.mem (refPtr d) 8 (Slot.va a 0) ∧ Entry t.mem d i := by
  obtain ⟨u,guard,rfl⟩ := out.trace
  have layout := out.layout
  have w := footprint layout u i
  have above : (physical (New.sp d + 64)).toNat = initStackPA.toNat + (d-240+64) :=
    (area layout).start
  have saved : (physical (refPtr d)).toNat = initStackPA.toNat + (d-240+128) :=
    (layout.slot 128).2
  have top := layout.room.upper
  have dep := layout.depth
  have after := Nat.le_trans Dfs.Root.stackBelow (guard.lock.frame.afterDataAt p 0 (by decide))
  exact ⟨guard.lock.keep p w (by omega),w.keep guard.count (.inl (by omega)),
    keepArgs layout guard.locals w (.inl (Nat.le_of_eq above.symm)),
    fun ok => w.has (guard.space ok),⟨guard.saved.1,w.keep guard.saved.2 (.inl (by omega))⟩,
    recordedEntry layout guard.space i⟩

theorem SentAt.registers (out : SentAt b s t a l rank d source hi i) :
    t.regs.get 2 = New.sp d ∧ t.regs.get 1 = afterPC ∧ t.regs.get 10 = arg d ∧
    t.regs.get 11 = Stack.addr d + 327 ∧ t.regs.get 12 = source ∧
    t.regs.get 22 = Slot.va a 0 ∧ t.regs.get 20 = rank ∧
    ∀ k : BitVec 5, k ∈ [3,8,9,18,19,21,23,24,25,26,27] → t.regs.get k = s.regs.get k := by
  obtain ⟨u,guard,rfl⟩ := out.trace
  refine ⟨guard.stack,rfl,rfl,rfl,rfl,guard.slotPtr,guard.depth,?_⟩
  intro k hk
  have keep := guard.kept k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with h|h|h|h|h|h|h|h|h|h|h <;> subst k <;> exact keep

theorem SentAt.indirect (out : SentAt b s t a l rank d source hi i) (p : Plan b) (room : 336 ≤ d) :
    AllocEntry.Indirect b t a (depth d) (arg d) (refPtr d) 0 l := by
  obtain ⟨held,_,_,space,saved,entry⟩ := out.locked p
  have top : AllocEntry.top (depth d) = New.sp d := by
    unfold AllocEntry.top depth
    rw [show d - 336 + 96 = d - 240 by omega]
    rfl
  have call : AllocEntry.Room (depth d) := by
    have := out.layout.room.aligned
    have := out.layout.room.upper
    unfold depth
    exact ⟨by omega,by omega⟩
  have endAt := call.pastSpills
  rw [top] at endAt
  have layout := out.layout
  have base := layout.base
  change (physical (New.sp d)).toNat + 240 = initStackPA.toNat + d at base
  have first : (physical (arg d)).toNat = initStackPA.toNat + (d-240+64) :=
    (layout.slot 64).2
  have second : (physical (New.sp d + 72)).toNat = initStackPA.toNat + (d-240+72) :=
    (layout.slot 72).2
  have last : (physical (refPtr d)).toNat = initStackPA.toNat + (d-240+128) := (layout.slot 128).2
  have regs := out.registers
  have w := call.writes t
  refine ⟨regs.1.trans top.symm,regs.2.2.1,call,space,held.frame,held.level,
    ⟨entry.parent.1,w.keep entry.parent.2 (.inl (by omega))⟩,
    ⟨saved.1,w.keep saved.2 (.inl (by omega))⟩,?_⟩
  rw [arg,BitVec.add_assoc,show (64 : PAddr) + 8 = 72 by rfl]
  exact ⟨entry.value.1,w.keep entry.value.2 (.inl (by omega))⟩

variable (h : Missing b s a limit x d source lo hi i)
    (out : Sent b s t a limit x d source lo hi i)
include h out

theorem Sent.toAt (p : Plan b) :
    SentAt b s t a (Lock.byteLevel limit) 2 d source hi i := by
  obtain ⟨u,acq,rfl⟩ := out.trace
  exact ⟨h.toReadyAt.layout,_,(protect h acq p).toAt,rfl⟩

theorem Sent.locked (p : Plan b) :
    Lock.Held b t.mem a limit ∧ Word t.mem (Slot.pa b a 0) 2 0 ∧
      New.FrameArgs t.mem d source hi ∧ Walk.StackSpace t.mem ∧
      PadIntegral.Read imageBank t.mem (refPtr d) 8 (Slot.va a 0) ∧ Entry t.mem d i :=
  ⟨((Sent.toAt h out p).locked p).1.toHeld,((Sent.toAt h out p).locked p).2⟩

theorem Sent.registers :
    t.regs.get 2 = New.sp d ∧ t.regs.get 1 = afterPC ∧ t.regs.get 10 = arg d ∧
    t.regs.get 11 = Stack.addr d + 327 ∧ t.regs.get 12 = source ∧
    t.regs.get 22 = Slot.va a 0 ∧ t.regs.get 20 = 2 ∧
    ∀ k : BitVec 5, k ∈ [3,8,9,18,19,21,23,24,25,26,27] → t.regs.get k = s.regs.get k := by
  obtain ⟨u,acq,rfl⟩ := out.trace
  refine ⟨(acq.keeps 2 (by decide)).trans h.stack,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with h|h|h|h|h|h|h|h|h|h|h <;> subst k <;> exact acq.keeps _ (by decide)

theorem Sent.indirect (p : Plan b) (room : 336 ≤ d) :
    AllocEntry.Indirect b t a (depth d) (arg d) (refPtr d) 0 (Lock.byteLevel limit) :=
  (Sent.toAt h out p).indirect p room

end M0.Runtime.Kspace.Table.Cursor.Child
