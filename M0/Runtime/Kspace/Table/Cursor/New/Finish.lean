import M0.Runtime.Kspace.Table.Cursor.New.Root

/-! Restore the physical root and prepare the index and offset masks. -/
namespace M0.Runtime.Kspace.Table.Cursor.New
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

open Pool.Transfer
open PadIntegral (Read)
open PadIntegral (core move literal branch)

variable {s t u : State} {root limit : PAddr} {d : Nat} {m n : Memory}

def recorded (s : State) (root limit : PAddr) (d : Nat) : State :=
  let t := cached s root limit d
  let m := put (physical (sp d + 24)) 8 descriptorBias t.mem
  ⟨t.regs.set 8 root,put (physical (sp d + 16)) 8 (direct limit) m⟩

def result (s : State) (root limit : PAddr) (d : Nat) : State :=
  let t := recorded s root limit d
  let r := ((t.regs.set 24 (direct limit + (-1))).set 11 15).set 20 4
  ⟨(r.set 11 Pool.Finish.Drop.bias).set 9 root,
    put (physical (sp d + 32)) 8 Pool.Finish.Drop.bias t.mem⟩

theorem cacheSpace (h : Ready s root limit d) : Walk.StackSpace (cached s root limit d).mem :=
  fun ok => (Writes.store (prepared s root limit d).mem (physical (sp d + 40)) 8
    indexMask).has (openSpace h ok)

theorem biasRun (h : Ready s root limit d) :
    Early.run biasPC (cached s root limit d) bias imageBank =
      some (setupPC,recorded s root limit d) := by
  have slot := h.layout.slot 24
  have last := h.layout.slot 16
  have put := Writes.store (cached s root limit d).mem (physical (sp d + 24)) 8 descriptorBias
  apply Instruction.link (ops := rv_ops% bias) (by kernel_rfl)
  erw [Segment.store (op := .sd) (va := sp d + 24) slot.1.1
      (cacheSpace h slot.1.2) descriptorBias,
    Segment.add root (by exact Pool.Finish.Drop.physicalAddress h.aligned),
    Segment.store (op := .sd) (va := sp d + 16) last.1.1
      (put.has (cacheSpace h last.1.2)) (direct limit)]
  rfl

theorem recordSpace (h : Ready s root limit d) : Walk.StackSpace (recorded s root limit d).mem :=
  let m := (cached s root limit d).mem
  let n := put (physical (sp d + 24)) 8 descriptorBias m
  fun ok => (Writes.store n (physical (sp d + 16)) 8 (direct limit)).has
    ((Writes.store m (physical (sp d + 24)) 8 descriptorBias).has (cacheSpace h ok))

theorem setupRun (h : Ready s root limit d) :
    Early.run setupPC (recorded s root limit d) setup imageBank =
      some (exitPC,result s root limit d) := by
  have slot := h.layout.slot 32
  apply Instruction.link (ops := rv_ops% setup) (by kernel_rfl)
  erw [Steps.addi (direct limit + (-1)),literal 15,literal 4,Segment.shl Pool.Finish.Drop.bias,
    Segment.store (op := .sd) (va := sp d + 32) slot.1.1
      (recordSpace h slot.1.2) Pool.Finish.Drop.bias,move root,Steps.jump exitPC]
  rfl

theorem execute (h : Ready s root limit d) :
    Early.run entry s sites imageBank = some (exitPC,result s root limit d) :=
  Early.run_chain (checksRun h)
    (Early.run_chain (Early.run_chain (Early.run_chain (handleRun h) (rootRun h)) (cacheRun h))
      (Early.run_chain (biasRun h) (setupRun h)))


end M0.Runtime.Kspace.Table.Cursor.New
