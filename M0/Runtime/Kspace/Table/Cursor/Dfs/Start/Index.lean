import M0.Runtime.Kspace.Table.Cursor.Dfs.Start.Spec
import M0.Runtime.Kspace.Table.AllocEntry.Install.Prepare
import M0.Runtime.Kspace.Table.Enter.Lookup

/-! Derive the word address from the live descriptor. Reuse the
page and slot address lemmas from construction for the inverse map. -/
namespace M0.Runtime.Kspace.Table.Cursor.Dfs.Start
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Iris
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000

open Pool.Transfer
open PadIntegral (Read core move literal branch)
variable {b : BootConfig} {s t u : State} {a : PAddr} {d : Nat}
    {m : Memory} {l : BitVec 8}
variable {r : Slice}

def indexed (s : State) (a : PAddr) (r : Slice) :=
  let i := Enter.ord r.first
  let t := (s.set 12 (Slot.va a 0 >>> 6)).set 20 (i * r.depth.word)
  ((t.set 14 (i+1)).set 15 (Enter.offset r.first)).set 24 (r.depth.word * (i+1))

def located (s : State) (a : PAddr) (i : Nat) :=
  let t := (s.set 12 ((Slot.va a 0 >>> 6) <<< 12)).set 14 15
  let t := (t.set 12 (((Slot.va a 0 >>> 6) <<< 12) + Enter.offset i)).set 15 512
  ((t.set 14 Clear.delta).set 15 (Enter.ord (512  - i))).set 23 (wordAt (direct a) i)

theorem indexRun (node : s.regs.get 21 = Slot.va a 0)
    (stride : s.regs.get 22 = r.depth.word) (first : s.regs.get 11 = Enter.ord r.first) :
    Early.run indexPC s index imageBank = some (basePC,indexed s a r) := by
  have prod : s.regs.get 11 * s.regs.get 22 = Enter.ord r.first * r.depth.word := by rw [first,stride]
  have shift : s.regs.get 11 <<< 3 = Enter.offset r.first := by
    rw [first,AllocEntry.Install.shift]
  have upper : s.regs.get 22 * (Enter.ord r.first + 1) = r.depth.word * (Enter.ord r.first + 1) :=
    congrArg (· * (Enter.ord r.first + 1)) stride
  apply Instruction.link (ops := rv_ops% index) (by kernel_rfl)
  erw [Segment.shr (Slot.va a 0 >>> 6) (by exact congrArg (fun x : PAddr => x >>> 6) node),
    Steps.alu (Enter.ord r.first * r.depth.word) (by exact prod),
    Steps.addi (Enter.ord r.first + 1) (by exact congrArg (· + 1) first),
    Segment.shl (Enter.offset r.first) (by exact shift),
    Steps.alu (r.depth.word * (Enter.ord r.first + 1)) (by exact upper)]
  rfl

theorem subWord {i j : Nat} (le : i ≤ j) : Enter.ord j - Enter.ord i = Enter.ord (j - i) := by
  have add : Enter.ord j = Enter.ord (j - i) + Enter.ord i := by
    unfold Enter.ord
    rw [← BitVec.ofNat_add,Nat.sub_add_cancel le]
  rw [add,BitVec.add_sub_cancel]

theorem baseRun {i : Nat} (aligned : a.toNat % 4096 = 0) (hi : i < 512)
    (node : s.regs.get 12 = Slot.va a 0 >>> 6) (first : s.regs.get 11 = Enter.ord i)
    (slot : s.regs.get 15 = Enter.offset i) :
    Early.run basePC s base imageBank = some (limitPC,located s a i) := by
  have addr : (((Slot.va a 0 >>> 6) <<< 12) + Enter.offset i) + Clear.delta = wordAt (direct a) i := by
    rw [BitVec.add_assoc,BitVec.add_comm (Enter.offset i),Enter.address aligned]
  have left : 512 - s.regs.get 11 = Enter.ord (512 - i) := by
    rw [first]
    exact subWord (Nat.le_of_lt hi)
  apply Instruction.link (ops := rv_ops% base) (by kernel_rfl)
  erw [Segment.shl ((Slot.va a 0 >>> 6) <<< 12) (by exact congrArg (fun x : PAddr => x <<< 12) node),
    literal 15,Segment.add (((Slot.va a 0 >>> 6) <<< 12) + Enter.offset i)
      (by exact congrArg (((Slot.va a 0 >>> 6) <<< 12) + ·) slot),
    literal 512,Segment.shl Clear.delta,Steps.sub (Enter.ord (512 - i)) (by exact left),
    Segment.add (wordAt (direct a) i) (by exact addr)]
  rfl

end M0.Runtime.Kspace.Table.Cursor.Dfs.Start
