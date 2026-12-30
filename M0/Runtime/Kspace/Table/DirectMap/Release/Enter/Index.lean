import M0.Runtime.Kspace.Table.DirectMap.Release.Enter.Code
import M0.Runtime.Kspace.Table.DirectMap.Release.Enter.Spec
import M0.Runtime.Kspace.Table.Cursor.Dfs.Start.Index

/-! The assembly computes the address with the exclusive end index
and a bias reduced by eight. A nonempty slice turns this into the
last word belonging to the requested range. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Release.Enter
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Cursor.Dfs.Start (Slice)
open Report (Word)
open Iris

set_option maxRecDepth 65536
set_option maxHeartbeats 2600000

variable {b : BootConfig} {s t : State} {a : PAddr} {d : Nat} {r : Slice}

open Table.Enter (ord)

def indexed (s : State) (a : PAddr) (r : Slice) :=
  let t := (s.set 10 (Slot.va a 0 >>> 6)).set 12 (ord (r.stop-1))
  let t := t.set 26 (r.depth.word * ord r.stop)
  (t.set 19 (r.depth.word * ord (r.stop-1))).set 12 (Table.Enter.offset r.stop)

def located (s : State) (a : PAddr) (i : Nat) :=
  let t := (s.set 10 ((Slot.va a 0 >>> 6) <<< 12)).set 13 15
  let t := t.set 10 (((Slot.va a 0 >>> 6) <<< 12) + Table.Enter.offset i)
  let t := (t.set 13 Clear.delta).set 13 (Clear.delta + (-8))
  (t.set 23 513).set 24 (wordAt (direct a) (i-1))

theorem indexRun (valid : r.Valid) (node : s.regs.get 8 = Slot.va a 0)
    (stride : s.regs.get 20 = r.depth.word) (stop : s.regs.get 21 = ord r.stop) :
    Early.run indexPC s index imageBank = some (basePC,indexed s a r) := by
  have pos := (Slice.indices valid).1
  have prev : s.regs.get 21 + (-1) = ord (r.stop-1) := by
    rw [stop,←BitVec.sub_eq_add_neg]
    exact Cursor.Dfs.Start.subWord (i := 1) (by omega)
  have upper : s.regs.get 20 * s.regs.get 21 = r.depth.word * ord r.stop := by rw [stride,stop]
  have lower : s.regs.get 20 * ord (r.stop-1) = r.depth.word * ord (r.stop-1) := by rw [stride]
  have shift : s.regs.get 21 <<< 3 = Table.Enter.offset r.stop := by
    rw [stop,AllocEntry.Install.shift]
  apply Instruction.link (ops := rv_ops% index) (by kernel_rfl)
  erw [Segment.shr (Slot.va a 0 >>> 6) (by exact congrArg (fun x : PAddr => x >>> 6) node),
    Steps.addi (ord (r.stop-1)) (by exact prev),Steps.alu (r.depth.word * ord r.stop) (by exact upper),
    Steps.alu (r.depth.word * ord (r.stop-1)) (by exact lower),
    Segment.shl (Table.Enter.offset r.stop) (by exact shift)]
  rfl

theorem lastWord {i : Nat} (aligned : a.toNat % 4096 = 0) (pos : 0 < i) :
    (((Slot.va a 0 >>> 6) <<< 12) + Table.Enter.offset i) + (Clear.delta + (-8)) =
      wordAt (direct a) (i-1) := by
  rw [←BitVec.add_assoc,BitVec.add_assoc _ _ Clear.delta,BitVec.add_comm (Table.Enter.offset i),
    Table.Enter.address aligned]
  have succ : wordAt (direct a) (i-1) + 8 = wordAt (direct a) i := by
    unfold wordAt
    rw [BitVec.add_assoc,show (8 : PAddr) = BitVec.ofNat 64 8 by rfl,←BitVec.ofNat_add,
      ←Nat.mul_succ,show (i-1).succ = i by omega]
  rw [←succ,BitVec.add_assoc,show (8 : PAddr) + (-8) = 0#64 by decide,BitVec.add_zero]

theorem locateRun {i : Nat} (aligned : a.toNat % 4096 = 0) (pos : 0 < i)
    (node : s.regs.get 10 = Slot.va a 0 >>> 6) (off : s.regs.get 12 = Table.Enter.offset i) :
    Early.run basePC s locate imageBank = some (limitPC,located s a i) := by
  apply Instruction.link (ops := rv_ops% locate) (by kernel_rfl)
  erw [Segment.shl ((Slot.va a 0 >>> 6) <<< 12) (by exact congrArg (fun x : PAddr => x <<< 12) node),
    PadIntegral.literal 15,Segment.add (((Slot.va a 0 >>> 6) <<< 12) + Table.Enter.offset i)
      (by exact congrArg (((Slot.va a 0 >>> 6) <<< 12) + ·) off),
    Segment.shl Clear.delta,Steps.addi (Clear.delta + (-8)),PadIntegral.literal 513,
    Segment.add (wordAt (direct a) (i-1)) (by exact lastWord aligned pos)]
  rfl

end M0.Runtime.Kspace.Table.DirectMap.Release.Enter
