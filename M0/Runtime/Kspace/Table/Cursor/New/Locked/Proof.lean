import M0.Runtime.Kspace.Table.Cursor.New.Locked.Spec

/-! Spill the new guard at sp+128. This is above the local words and
immediately below the callee saves. The following byte load is from
the descriptor for this guard, not the just-released parent. -/
namespace M0.Runtime.Kspace.Table.Cursor.New.Locked
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

open Iris
open PadIntegral (Read)

variable {b : BootConfig} {s t u v z : State} {a source lo hi : PAddr} {d : Nat}
    {g : Pack.Guard} {q : RegMap}

def spilled (s : State) (d : Nat) (a : PAddr) : State :=
  ⟨s.regs,put (physical (sp d + 128)) 8 (Slot.va a 0) s.mem⟩

def ranked (s : State) (d : Nat) (a : PAddr) (g : Pack.Guard) :=
  (spilled s d a).set 8 g.level

def outgoing (s : State) (a : PAddr) (d : Nat) (source lo hi : PAddr) (g : Pack.Guard) :=
  Lock.resultAt (ranked s d a g) g.level d source lo hi (base g lo)

theorem legal (g : Pack.Guard) :
    bcond .BGEU (Lock.amountAt g.level) 52 = false ∧
      (g.level.setWidth 8).setWidth 64 = g.level := by
  rcases g.cases with rfl|rfl|rfl|rfl <;> decide +kernel

theorem write (s : State) (a : PAddr) (d : Nat) :
    Writes s.mem (spilled s d a).mem (physical (sp d + 128)) 8 :=
  Writes.store s.mem _ _ _

namespace Ready
variable (h : Ready b s a d source lo hi g)
include h

theorem saveRun : Early.run Lock.savePC s Lock.save imageBank = some (Lock.levelPC,spilled s d a) := by
  have slot := h.layout.slot 128
  apply Instruction.link (ops := rv_ops% Lock.save) (by kernel_rfl)
  erw [Segment.store (op := .sd) (va := sp d + 128) slot.1.1 (h.space slot.1.2)
    (Slot.va a 0) (by exact congrArg (· + 128) h.stack) (by exact h.descriptor)]
  rfl

theorem retained (p : Plan b) :
    Lock.HeldAt b (spilled s d a).mem a (g.level.setWidth 8) := by
  apply h.held.keep p (write s a d)
  have off : (physical (sp d + 128)).toNat = initStackPA.toNat + (d-240+128) :=
    (h.layout.slot 128).2
  have := h.layout.room.upper
  have := h.layout.depth
  omega

theorem localsAfter : FrameArgs (spilled s d a).mem d source hi := by
  apply Pack.copyLocals h.locals
  intro i al bound x word
  have off := (h.layout.slot i al (by omega)).2
  have out : (physical (sp d + 128)).toNat = initStackPA.toNat + (d-240+128) :=
    (h.layout.slot 128).2
  exact (write s a d).keep word (.inr (by omega))

theorem sent (p : Plan b) : Sent b s (outgoing s a d source lo hi g) a d source lo hi g := by
  have slot := h.layout.slot 128
  exact ⟨⟨h.stack,rfl,rfl,rfl,rfl,rfl,rfl,rfl,slot.1.1,same (h.space slot.1.2) (Slot.va a 0)⟩,
    rfl,rfl,h.start,h.descriptor,rfl,h.retained p,write s a d,h.localsAfter,
    fun ok => (write s a d).has (h.space ok)⟩

end Ready

end M0.Runtime.Kspace.Table.Cursor.New.Locked
