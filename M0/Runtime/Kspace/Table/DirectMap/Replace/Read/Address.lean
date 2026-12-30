import M0.Runtime.Kspace.Table.DirectMap.Replace.Read.Spec
import M0.Runtime.Kspace.Table.DirectMap.Check.Inspect
import M0.Runtime.PadIntegral.Bitwise

/-! The OR in replace_cur_entry adds the table offset because the
low twelve bits of a page base are zero. This calculation applies
to every index of a 512-entry page, including the last one. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Replace.Read
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Cursor.New.Pack (selected)

set_option maxRecDepth 32768
set_option maxHeartbeats 1600000

variable {s t u : State} {bank : RamBank} {a base limit pte : PAddr} {d : Nat}

open Table.Enter (ord offset)
open Pool.Transfer.Caller (andi)
variable {i : Nat}

theorem disjointAdd (x : PAddr) (small : i < 512) :
    (x <<< 12) ||| offset i = (x <<< 12) + offset i := by
  have hi : (offset i).toNat < 2^12 := by
    rw [Table.Enter.offset,BitVec.toNat_ofNat]
    omega
  have pos : (x <<< 12).toNat = (x.toNat % 2^52) <<< 12 := by
    rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,Nat.shiftLeft_eq]
    omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or,BitVec.toNat_add,pos,← Nat.shiftLeft_add_eq_or_of_lt hi,Nat.shiftLeft_eq]
  exact (Nat.mod_eq_of_lt (by omega)).symm

theorem resolve (aligned : a.toNat % 4096 = 0) (small : i < 512) :
    (((Slot.va a 0 >>> 6) <<< 12) ||| offset i) + Clear.delta = wordAt (direct a) i := by
  rw [disjointAdd _ small,BitVec.add_assoc,BitVec.add_comm (offset i)]
  exact Table.Enter.address aligned i

def indexed (s : State) (a : PAddr) (i : Nat) :=
  let t := (s.set 11 (Slot.va a 0 >>> 6)).set 13 (ord i)
  ((t.set 11 ((Slot.va a 0 >>> 6) <<< 12)).set 14 (offset i)).set 15 15

def addressed (s : State) (a : PAddr) (i : Nat) :=
  let t := s.set 11 (((Slot.va a 0 >>> 6) <<< 12) ||| offset i)
  (t.set 15 Clear.delta).set 11 (wordAt (direct a) i)

theorem indexRun (desc : s.regs.get 11 = Slot.va a 0) (bits : s.regs.get 13 &&& 511 = ord i) :
    Early.run indexPC s index imageBank = some (addressPC,indexed s a i) := by
  apply Instruction.link (ops := rv_ops% index) (by kernel_rfl)
  erw [Segment.shr (Slot.va a 0 >>> 6) (by exact congrArg (fun x : PAddr => x >>> 6) desc),
    andi (ord i) (by exact bits),Segment.shl ((Slot.va a 0 >>> 6) <<< 12),
    Segment.shl (offset i) (by exact AllocEntry.Install.shift _),PadIntegral.literal 15]
  rfl

theorem addressRun (page : s.regs.get 11 = (Slot.va a 0 >>> 6) <<< 12)
    (slot : s.regs.get 14 = offset i) (bias : s.regs.get 15 = 15)
    (aligned : a.toNat % 4096 = 0) (small : i < 512) :
    Early.run addressPC s address imageBank = some (loadPC,addressed s a i) := by
  have combine : s.regs.get 11 ||| s.regs.get 14 = ((Slot.va a 0 >>> 6) <<< 12) ||| offset i := by
    rw [page,slot]
  have delta : s.regs.get 15 <<< 47 = Clear.delta := by rw [bias]; rfl
  apply Instruction.link (ops := rv_ops% address) (by kernel_rfl)
  erw [PadIntegral.combine (((Slot.va a 0 >>> 6) <<< 12) ||| offset i) (by exact combine),
    Segment.shl Clear.delta (by exact delta),
    Segment.add (wordAt (direct a) i) (by exact resolve aligned small)]
  rfl

end M0.Runtime.Kspace.Table.DirectMap.Replace.Read
