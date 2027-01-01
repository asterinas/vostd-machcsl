import M0.Runtime.Kspace.Table.Cursor.Child.Advance.Link

/-! The new guard is retained on a stop. Otherwise the caller is at
level two, and compares both 2 MiB indices before an optimistic read. -/
namespace M0.Runtime.Kspace.Table.Cursor.Child.Advance
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Iris Iris.BI Iris.ProofMode

set_option maxHeartbeats 2700000
set_option maxRecDepth 65536

variable {b : BootConfig} {s t u v w y z c : State} {a child word old limit source lo hi : PAddr}
    {d i : Nat} {l : BitVec 8} {rank : PAddr}

open PadIntegral (branch)
open Pool.Transfer.Caller (andi)
variable {order : PAddr}

def descend (rank order lo hi : PAddr) : Bool :=
  decide (rank = 2 ∧ order = 1 ∧ slotAt 21 lo = slotAt 21 (hi+(-1)))

def target (more : Bool) := if more then savePC else Lock.savePC

structure Check (s : State) (a rank order lo hi : PAddr) : Prop where
  rankReg : s.regs.get 20 = rank
  ranks : rank = 1 ∨ rank = 2
  orderReg : s.regs.get 21 = order
  orders : order = 1 ∨ order = 2 ∨ order = 3
  tag : s.regs.get 10 = 1
  page : s.regs.get 9 = a
  descriptor : s.regs.get 22 = Slot.va a 0
  start : s.regs.get 19 = lo
  last : s.regs.get 24 = hi + (-1)
  base : s.regs.get 26 = direct 0

structure Checked (s t : State) (lo : PAddr) (more : Bool) : Prop where
  kept : ∀ k : BitVec 5, k ∉ [10,11,12,13,18,20,27] → t.regs.get k = s.regs.get k
  mem : t.mem = s.mem
  missing : more = true → t.regs.get 18 = Enter.ord (slotAt 21 lo) ∧ t.regs.get 20 = 1

def selectRows := code Find.test ++ code compare ++ code (Find.rootPath ++ held)
def liveRows := Lock.deletedRows ++ code Lock.branch
def inspectRows := code locate ++ code Find.read ++ code blank
def checkRows := (selectRows ++ liveRows) ++ inspectRows

theorem testRun (h : Check s a rank order lo hi) :
    Early.run Find.entry s Find.test imageBank =
      some (if rank = 2 ∧ order = 1 then Find.comparePC else Find.rootPC,s.set 11 rank) := by
  have mask : s.regs.get 20 &&& 255 = rank := by
    rw [h.rankReg]
    rcases h.ranks with rfl|rfl <;> rfl
  have dest : bcond .BGEU (s.regs.get 21) rank = decide (¬ (rank = 2 ∧ order = 1)) := by
    rw [h.orderReg]
    rcases h.ranks with rfl|rfl <;> rcases h.orders with rfl|rfl|rfl <;> decide +kernel
  apply Instruction.link (ops := rv_ops% Find.test) (by kernel_rfl)
  erw [andi rank (by exact mask),
    branch (dest := Find.rootPC) (decide (¬ (rank = 2 ∧ order = 1))) (by decide +kernel)
      (by exact dest) (by kernel_rfl)]
  by_cases go : rank = 2 ∧ order = 1
  · rw [ite_eq_left go,decide_eq_false (fun bad => bad go)]
    rfl
  rw [ite_eq_right go,decide_eq_true go]
  rfl

def indexed (s : State) (lo hi : PAddr) :=
  let t := ((s.set 12 16).set 12 18).set 12 21
  let t := (t.set 13 (lo >>> 21)).set 12 ((hi+(-1)) >>> 21)
  (t.set 18 (Enter.ord (slotAt 21 lo))).set 12 (Enter.ord (slotAt 21 (hi+(-1))))

theorem compareRun (top : s.regs.get 20 = 2) (start : s.regs.get 19 = lo)
    (last : s.regs.get 24 = hi + (-1)) :
    Early.run Find.comparePC s compare imageBank =
      some (if slotAt 21 lo = slotAt 21 (hi+(-1)) then probePC else Find.rootPC,indexed s lo hi) := by
  apply Instruction.link (ops := rv_ops% compare) (by kernel_rfl)
  erw [Segment.shl 16 (by change s.regs.get 20 <<< 3 = _; rw [top]; rfl),
    Segment.add 18 (by change 16 + s.regs.get 20 = _; rw [top]; rfl),Steps.addi 21,
    Steps.alu (lo >>> 21) (by rw [← start]; rfl),
    Steps.alu ((hi + (-1)) >>> 21) (by rw [← last]; rfl),
    andi (Enter.ord (slotAt 21 lo)) (by exact indexAt 21 lo),
    andi (Enter.ord (slotAt 21 (hi + (-1)))) (by exact indexAt 21 _),
    branch (dest := Find.rootPC) (decide (slotAt 21 lo ≠ slotAt 21 (hi+(-1)))) (by decide +kernel)
      (by exact differsAt _ _ _) (by kernel_rfl)]
  by_cases eq : slotAt 21 lo = slotAt 21 (hi+(-1))
  · rw [ite_eq_left eq,decide_eq_false (fun bad => bad eq)]
    rfl
  rw [ite_eq_right eq,decide_eq_true eq]
  rfl

theorem heldRun (tag : s.regs.get 10 = 1) :
    Early.run Find.rootPC s (Find.rootPath ++ held) imageBank =
      some (Lock.deletedPC,s.set 10 1) := by
  apply Instruction.link (ops := rv_ops% (Find.rootPath ++ held)) (by kernel_rfl)
  erw [andi 1 (by change s.regs.get 10 &&& 1 = _; rw [tag]; rfl),
    branch (dest := Find.exitPC) false (by decide +kernel) rfl (by kernel_rfl),
    Steps.jump Lock.deletedPC]
  rfl

theorem branchRun (s : State) :
    Early.run Lock.branchPC (s.set 10 0) Lock.branch imageBank =
      some (Lock.savePC,s.set 10 0) := by
  apply Instruction.link (ops := rv_ops% Lock.branch) (by kernel_rfl)
  erw [branch (dest := Lock.savePC) true (by decide +kernel) (by rfl) (by kernel_rfl)]
  rfl

end M0.Runtime.Kspace.Table.Cursor.Child.Advance
