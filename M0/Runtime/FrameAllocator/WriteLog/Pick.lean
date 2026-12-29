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

def picked (m : Memory) :=
  put (physical (stack+15)) 1 6 (put (physical (stack+32)) 8 (record+16) m)

def selected (r : RegMap) :=
  let q := ((r.set 12 6).set 13 1).set 14 0
  (q.set 11 (record+16)).set 11 (stack+15)

structure Picked (m t : Memory) : Prop where
  writes : Writes m t (physical stack) 88
  level : Word t (physical (stack+15)) 1 6
  ptr : Word t (physical (stack+32)) 8 (record+16)

variable {s : State} {lo hi : PAddr} {m : Memory}

theorem pickRun (h : Ready s lo hi) (saved : Dispatched s m) :
    Early.run fallbackPC ⟨setup s.regs,m⟩ pick imageBank =
      some (recordPC,⟨selected (setup s.regs),picked m⟩) ∧ Picked m (picked m) := by
  have level : Read imageBank m (Take.stack+0x1c4) 1 6 :=
    ⟨by decide +kernel,saved.writes.keep h.fields.level (by decide +kernel)⟩
  have one : Read imageBank m record 8 1 :=
    ⟨by decide +kernel,saved.writes.keep h.fields.enabled (by decide +kernel)⟩
  have zero : Read imageBank m (Take.stack+0x188) 8 0 :=
    ⟨by decide +kernel,saved.writes.keep h.fields.zero (by decide +kernel)⟩
  have slot : Has m (physical (stack+32)) 8 := saved.writes.has (h.space (by decide +kernel))
  have byte : Has m (physical (stack+15)) 1 :=
    saved.writes.has (Segment.narrow (h.space (by decide +kernel)) (by decide))
  have wrote := byte.put (physical (stack+32)) 8 (record+16)
  constructor
  · apply Instruction.link pickDecoded
    unfold pickOps
    erw [PadIntegral.load (op := .lbu) level (by
        change record + BitVec.signExtend 64 (0x44#12) = _; decide +kernel),
      Segment.deref one,
      PadIntegral.load (op := .ld) zero (by change record+8 = _; decide +kernel),
      Steps.addi (record+16),
      Segment.store (op := .sd) (by decide +kernel) slot (record+16),
      Steps.addi (stack+15),
      Segment.store (op := .sb) (by decide +kernel) wrote 6]
    rfl
  refine ⟨((Writes.store _ _ _ _).widen ?_ ?_).trans ((Writes.store _ _ _ _).widen ?_ ?_),
    same wrote _,other (same slot _) ?_ _⟩
  all_goals decide +kernel

end M0.Runtime.FrameAllocator.WriteLog
