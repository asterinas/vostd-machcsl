import M0.Runtime.FrameAllocator.WriteLog.Dispatch
import M0.Runtime.Metadata.Borrow.Segment.Subword

/-! Follow the fallback block. The level is read at byte offset 68 of
the caller's record and spilled next to the aligned argument fields. -/
namespace M0.Runtime.FrameAllocator.WriteLog
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open FrameMeta (csrPC setupPC shiftPC formatPC)
open Report (Word)
open PadIntegral (Read)
open M0.Early.Instruction (execute)

set_option maxRecDepth 65536
set_option maxHeartbeats 1300000

def pickOps : List Instruction :=
  let p := fallbackPC
  [⟨p,p+4,.load .lbu 12 11 0x44⟩,
   ⟨p+4,p+6,.load .ld 13 11 0⟩,
   ⟨p+6,p+8,.load .ld 14 11 8⟩,
   ⟨p+8,p+10,.core (.simple (.addi 11 11 16))⟩,
   ⟨p+10,p+12,.store .sd 2 11 0x20⟩,
   ⟨p+12,p+16,.core (.simple (.addi 11 2 15))⟩,
   ⟨p+16,recordPC,.store .sb 2 12 15⟩]

theorem pickDecoded : pick.map Site.instruction = pickOps := by kernel_rfl

def picked (d : Place) (m : Memory) :=
  put (physical (d.stack+15)) 1 6 (put (physical (d.stack+32)) 8 (d.record+16) m)

def selected (d : Place) (r : RegMap) :=
  let q := ((r.set 12 6).set 13 1).set 14 0
  (q.set 11 (d.record+16)).set 11 (d.stack+15)

structure Picked (d : Place) (m t : Memory) : Prop where
  writes : Writes m t (physical d.stack) 88
  level : Word t (physical (d.stack+15)) 1 6
  ptr : Word t (physical (d.stack+32)) 8 (d.record+16)

variable {d : Place} {s : State} {lo hi : PAddr} {m : Memory}

theorem pickRun (h : Ready s lo hi d) (saved : Dispatched d s m) :
    Early.run fallbackPC ⟨setup d s.regs,m⟩ pick imageBank =
      some (recordPC,⟨selected d (setup d s.regs),picked d m⟩) ∧ Picked d m (picked d m) := by
  have fields : Word s.mem (physical d.record) 8 1 ∧ Word s.mem (physical (d.record+8)) 8 0 ∧
      Word s.mem (physical (d.record+68)) 1 6 := by
    cases d <;> exact ⟨h.fields.enabled,h.fields.zero,h.fields.level⟩
  have level : Read imageBank m (d.record+68) 1 6 :=
    ⟨by cases d <;> decide +kernel,saved.writes.keep fields.2.2 (by cases d <;> decide +kernel)⟩
  have one : Read imageBank m d.record 8 1 :=
    ⟨by cases d <;> decide +kernel,saved.writes.keep fields.1 (by cases d <;> decide +kernel)⟩
  have zero : Read imageBank m (d.record+8) 8 0 :=
    ⟨by cases d <;> decide +kernel,saved.writes.keep fields.2.1 (by cases d <;> decide +kernel)⟩
  have slot : Has m (physical (d.stack+32)) 8 := saved.writes.has (h.space (by cases d <;> decide +kernel))
  have byte : Has m (physical (d.stack+15)) 1 :=
    saved.writes.has (Segment.narrow (h.space (by cases d <;> decide +kernel)) (by decide))
  have wrote := byte.put (physical (d.stack+32)) 8 (d.record+16)
  constructor
  · apply Instruction.link pickDecoded
    unfold pickOps
    erw [PadIntegral.load (op := .lbu) level (by
        change d.record + BitVec.signExtend 64 (0x44#12) = _; cases d <;> decide +kernel),
      Segment.deref one,
      PadIntegral.load (op := .ld) zero (by change d.record+8 = _; cases d <;> decide +kernel),
      Steps.addi (d.record+16),
      Segment.store (op := .sd) (by cases d <;> decide +kernel) slot (d.record+16),
      Steps.addi (d.stack+15),
      Segment.store (op := .sb) (by cases d <;> decide +kernel) wrote 6]
    rfl
  refine ⟨((Writes.store _ _ _ _).widen ?_ ?_).trans ((Writes.store _ _ _ _).widen ?_ ?_),
    same wrote _,other (same slot _) ?_ _⟩
  all_goals cases d <;> decide +kernel

end M0.Runtime.FrameAllocator.WriteLog
