import M0.Runtime.Kspace.Table.Cursor.Bounds
import M0.Runtime.Metadata.Borrow.Guard.Link
import M0.Runtime.Metadata.Borrow.Segment.Steps
import M0.Runtime.Metadata.Steps

/-! Save the returned root and call the existing guard helper with
a fresh return PC. The stack index and preemption count vary per call. -/
namespace M0.Runtime.Kspace.Table.Cursor
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

open PadIntegral (core move literal branch)
variable {s t u : State} {root limit : PAddr} {d : Nat} {x : BitVec 32}

def called (s : State) (root : PAddr) (d : Nat) : State :=
  let r := (s.regs.set 8 (Slot.va root 0)).set 1 (PcRel.upper guardPC KA.incGuard)
  ⟨r.set 1 resumePC,put (physical (Stack.addr d)) 8 (Slot.va root 0) s.mem⟩

theorem Room.base (room : Room d) :
    Pool.Transfer.Slots.valid (Stack.addr d) ∧
      (physical (Stack.addr d)).toNat = initStackPA.toNat + d := by
  have := room.upper
  exact Pool.Transfer.Slots.slot d room.aligned (by omega)

theorem invokeRun (h : Ready s root limit x d) :
    Early.run entry s invoke imageBank = some (KA.incGuard,called s root d) := by
  apply Instruction.link (ops := rv_ops% invoke) (by kernel_rfl)
  erw [move (Slot.va root 0) h.frame,
    Segment.store (op := .sd) (va := Stack.addr d) h.room.base.1.1
      (h.space h.room.base.1.2) (Slot.va root 0)
      (by change s.regs.get 2 + 0 = _; rw [h.stack]; exact BitVec.add_zero _) (by exact h.frame),
    core 1 (PcRel.upper guardPC KA.incGuard)]
  kernel_rfl

theorem written (s : State) (root : PAddr) (d : Nat) :
    Writes s.mem (called s root d).mem (physical (Stack.addr d)) 8 :=
  Writes.store _ _ _ _

theorem counterEq (h : Ready s root limit x d) :
    Borrow.Guard.counter (called s root d).regs = KA.preemptInfo := by
  unfold Borrow.Guard.counter
  change s.regs.get 3 + _ = _
  rw [h.gp]
  decide +kernel

theorem guardReady (h : Ready s root limit x d) : Borrow.Guard.Ready x (called s root d) := by
  constructor <;> rw [counterEq h]
  · decide +kernel
  have before : initStackPA.toNat + initStackSize ≤ (physical KA.preemptInfo).toNat :=
    by decide +kernel
  have := h.room.upper
  exact (written s root d).keep h.counter (.inl (by rw [h.room.base.2]; omega))

structure Saved (s t : State) (root limit : PAddr) (x : BitVec 32) (d : Nat) : Prop where
  stack : t.regs.get 2 = Stack.addr d
  frame : t.regs.get 8 = Slot.va root 0
  keeps : ∀ k : BitVec 5, k ∉ [1,8,10,11,12] → t.regs.get k = s.regs.get k
  rootWord : Word t.mem (physical (Stack.addr d)) 8 (Slot.va root 0)
  space : Walk.StackSpace t.mem
  counter : Word t.mem (physical KA.preemptInfo) 4 (x + 1)
  maximum : Word t.mem (physical KA.maxPaddr) 8 limit
  writes : Writes (called s root d).mem t.mem (physical KA.preemptInfo) 4

theorem saved (h : Ready s root limit x d) (post : Borrow.Guard.Post x (called s root d) t) :
    Saved s t root limit x d := by
  have update := post.updated
  have write := post.writes
  rw [counterEq h] at update write
  have first := written s root d
  have below : (physical (Stack.addr d)).toNat + 8 ≤ initRoPA.toNat := by
    rw [h.room.base.2]
    have := h.room.upper
    have : initStackPA.toNat + initStackSize ≤ initRoPA.toNat := by decide +kernel
    omega
  refine ⟨?_,?_,?_,write.keep (same (h.space h.room.base.1.2) _)
      (.inr (Nat.le_trans below (by decide +kernel))),
    fun ok => write.has (first.has (h.space ok)),update,?_,write⟩
  · rw [post.regs]; exact h.stack
  · rw [post.regs]; rfl
  · intro k hk
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
    obtain ⟨i,j,a,b,c⟩ := hk
    simp only [post.regs,Borrow.Guard.resultAt,Borrow.Guard.addressRegsAt,
      called,RegMap.get,RegMap.set,ite_eq_right i,ite_eq_right j,ite_eq_right a,ite_eq_right b,
      ite_eq_right c]
  exact write.keep (first.keep h.maximum (.inl (Nat.le_trans below (by decide +kernel))))
    (by decide +kernel)

end M0.Runtime.Kspace.Table.Cursor
