import M0.Runtime.Kspace.Table.AllocEntry.Install.Spec
import M0.Code.Project

/-! The caller reads back its saved index and parent descriptor.
It stores a copy in the mutable Entry before the release fence. That
copy cannot overlap the parent reference reloaded after the store. -/
namespace M0.Runtime.Kspace.Table.AllocEntry.Install
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open PadIntegral (load)
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 1700000

variable {b : BootConfig} {s : State} {root pte : PAddr} {d i : Nat} {n : BitVec 16}

theorem shift (i : Nat) : Enter.ord i <<< 3 = Enter.offset i := by
  apply BitVec.eq_of_toNat_eq
  rw [Enter.ord,Enter.offset,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]
  omega

theorem address (aligned : root.toNat % 4096 = 0) (i : Nat) :
    Enter.offset i + Clear.delta + ((Slot.va root 0 >>> 6) <<< 12) =
      direct (wordAt root i) := by
  rw [BitVec.add_comm (Enter.offset i),BitVec.add_comm _ (((Slot.va root 0) >>> 6) <<< 12),
    Enter.address aligned,wordAt,wordAt,direct_add]

def prepared (s : State) (root pte : PAddr) (d i : Nat) : State :=
  let r := (s.regs.set 11 (Enter.ord i)).set 12 (Slot.va root 0)
  let r := (r.set 12 (Slot.va root 0 >>> 6)).set 11 (Enter.offset i)
  let r := (r.set 11 (Enter.offset i + Clear.delta)).set 12 ((Slot.va root 0 >>> 6) <<< 12)
  ⟨r.set 11 (direct (wordAt root i)),put (copyAt d) 8 pte s.mem⟩

def reloaded (s : State) (root pte : PAddr) (d i : Nat) :=
  (prepared s root pte d i).set 10 (Slot.va root 0)

theorem prepareRun (h : Input b s root d i pte n) :
    Early.run reprReturn s prepare imageBank = some (storePC,prepared s root pte d i) := by
  have copy := h.room.frame.pte
  have index : s.regs.get 8 + 16 = top d+24 := by rw [h.entry,BitVec.add_assoc]; rfl
  have place : s.regs.get 8 + 8 = top d+16 := by rw [h.entry,BitVec.add_assoc]; rfl
  have bias : Enter.offset i + s.regs.get 23 = Enter.offset i + Clear.delta := by rw [h.delta]
  apply Instruction.link (ops := rv_ops% prepare) (by kernel_rfl)
  erw [load (op := .ld) h.index (by exact index),Segment.deref h.frame (by exact h.parent),
    Segment.shr (Slot.va root 0 >>> 6),Segment.shl (Enter.offset i) (by exact shift i),
    Segment.add (Enter.offset i + Clear.delta) (by exact bias),Segment.shl ((Slot.va root 0 >>> 6) <<< 12),
    Segment.store (op := .sd) copy.1 (h.space copy.2) pte (by exact place) (by exact h.value),
    Segment.add (direct (wordAt root i)) (by exact address h.valid.aligned _)]
  kernel_rfl

theorem retained (h : Input b s root d i pte n) :
    PadIntegral.Read imageBank (prepared s root pte d i).mem (top d) 8 (Slot.va root 0) := by
  have store := Writes.store s.mem (copyAt d) 8 pte
  refine ⟨h.frame.1,store.keep h.frame.2 (.inr ?_)⟩
  rw [copyAt,h.room.frame.second]
  omega

theorem againRun (h : Input b s root d i pte n) :
    Early.run againPC (prepared s root pte d i) again imageBank =
      some (countPC,reloaded s root pte d i) := by
  apply Instruction.link (ops := rv_ops% again) (by kernel_rfl)
  erw [Segment.deref (retained h) (by exact h.parent)]
  rfl

theorem apartCount (p : Plan b) (room : Room d) (frame : Slot.Frame b root) :
    apart (Slot.pa b root 0) 2 (copyAt d) 8 := by
  have bound := room.upper
  have first := room.pastSpills
  have start := room.base
  have high : initStackPA.toNat + initStackSize ≤ M0.Runtime.Input.Tail.apPA.toNat := by decide +kernel
  have low := frame.afterDataAt p 0 (by decide)
  apply Or.inr
  rw [copyAt,room.frame.second]
  omega

end M0.Runtime.Kspace.Table.AllocEntry.Install
