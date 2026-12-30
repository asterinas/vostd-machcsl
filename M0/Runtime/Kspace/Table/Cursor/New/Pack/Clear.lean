import M0.Runtime.Kspace.Table.Cursor.New.Pack.Storage

/-! Clear the four discriminants, check the selected index, and
branch over the unreachable code for dropping an existing lock. -/
namespace M0.Runtime.Kspace.Table.Cursor.New.Pack
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)
open PadIntegral (Read)
open Pool.Transfer

set_option maxRecDepth 32768
set_option maxHeartbeats 2200000

variable {b : BootConfig} {s t u : State} {a limit : PAddr} {d : Nat} {m m' : Memory}

open PadIntegral (core move literal branch)

def tagged (s : State) (limit : PAddr) :=
  (s.set 10 (level limit + (-1))).set 11 3

def zeroed (s : State) (d : Nat) := State.mk s.regs (install s.mem (vacant d))

def indexed (s : State) (d : Nat) (limit : PAddr) :=
  let t := (s.set 10 ((level limit + (-1)) <<< 4)).set 11 (sp d + 64)
  t.set 10 (guardVA d limit)

def checked (s : State) (d : Nat) (limit : PAddr) :=
  (indexed (zeroed (tagged s limit) d) d limit).set 11 0

theorem tagRun (h : s.regs.get 8 = level limit) :
    Early.run entry s tag imageBank = some (zeroPC,tagged s limit) := by
  apply Instruction.link (ops := rv_ops% tag) (by kernel_rfl)
  erw [Steps.addi (level limit + (-1)) (by exact congrArg (· + (-1)) h),literal 3]
  rfl

theorem zeroRun (layout : Layout d) (space : Walk.StackSpace s.mem) (stack : s.regs.get 2 = sp d) :
    Early.run zeroPC s clear imageBank = some (indexPC,zeroed s d) := by
  have stores := cells layout space
  apply Instruction.link (ops := rv_ops% clear) (by kernel_rfl)
  erw [Segment.save stores (by exact congrArg (· + 64) stack),
    Segment.save stores.tail (by exact congrArg (· + 80) stack),
    Segment.save stores.tail.tail (by exact congrArg (· + 96) stack),
    Segment.save stores.tail.tail.tail (by exact congrArg (· + 112) stack)]
  rfl

theorem indexRun (stack : s.regs.get 2 = sp d) (idx : s.regs.get 10 = level limit + (-1))
    (bound : s.regs.get 11 = 3) :
    Early.run indexPC s index imageBank = some (testPC,indexed s d limit) := by
  have ok : bcond .BLTU (s.regs.get 11) (s.regs.get 10) = false := by
    rw [idx,bound,level]; split <;> decide +kernel
  have ptr : ((level limit + (-1)) <<< 4) + (sp d + 64) = guardVA d limit := by
    rw [BitVec.add_comm,BitVec.add_assoc,guardVA]
    apply congrArg (fun x : PAddr => sp d + x)
    unfold level offset
    split <;> decide +kernel
  apply Instruction.link (ops := rv_ops% index) (by kernel_rfl)
  erw [branch (dest := indexPC + 0xd8) false (by decide +kernel) (by exact ok)
      (by kernel_rfl),
    Segment.shl ((level limit + (-1)) <<< 4) (by change s.regs.get 10 <<< (4 : Nat) = _; rw [idx]),
    Steps.addi (sp d + 64) (by exact congrArg (· + 64) stack),
    Segment.add (guardVA d limit) (by exact ptr)]
  rfl

theorem testRun (h : Ready s a limit d) :
    Early.run entry s (((tag ++ clear) ++ index) ++ test) imageBank =
      some (setPC,checked s d limit) := by
  have prep := Early.run_chain (tagRun h.level) (zeroRun (s := tagged s limit) h.layout h.space h.stack)
  have go := indexRun (s := zeroed (tagged s limit) d) (limit := limit) (d := d) h.stack rfl rfl
  refine Early.run_chain (Early.run_chain prep go) ?_
  apply Instruction.link (ops := rv_ops% test) (by kernel_rfl)
  erw [Segment.deref (first h.layout h.space limit),
    branch (dest := setPC) true (by decide +kernel) (by rfl) (by kernel_rfl)]
  rfl

end M0.Runtime.Kspace.Table.Cursor.New.Pack
