import M0.Runtime.Kspace.Table.DirectMap.Release.Enter.Code
import M0.Runtime.Kspace.Table.DirectMap.Release.Enter.Spec

/-! The thirteen spills occupy the upper 104 bytes of the frame.
The descriptor supplying the level is outside the stack. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Release.Enter
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Cursor.Dfs.Start (Slice)
open Report (Word)
open Iris

set_option maxRecDepth 65536
set_option maxHeartbeats 2600000

variable {b : BootConfig} {s t : State} {a : PAddr} {d : Nat} {r : Slice}

open Pool.Transfer

def pushed (s : State) (d : Nat) := Callee.Frame.pushed bytes (sp d) s

def loaded (s : State) (d : Nat) (a : PAddr) (r : Slice) :=
  ((pushed s d).set 18 r.low).set 8 (Slot.va a 0)

namespace Room
variable (h : Room d)
include h

theorem saved : Slots.Area (d-112) 8 104 (Callee.Frame.slots bytes) := by
  obtain ⟨_,_,_⟩ := h
  exact Slots.area _ _ _ _ (by omega) (by omega) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

theorem layout : Callee.Frame.Layout bytes (sp d) :=
  ⟨h.saved.ready,h.saved.bounds,h.saved.apart⟩

theorem beginAt : (physical (sp d)).toNat + 112 = initStackPA.toNat + d := by
  obtain ⟨_,_,_⟩ := h
  rw [sp,(Slots.slot (d-112) (by omega) (by omega)).2]
  omega

theorem pushEdit (s : State) : Writes s.mem (pushed s d).mem (physical (sp d)) 112 := by
  have pos : (Callee.Frame.first bytes (sp d)).toNat = initStackPA.toNat + (d-112+8) :=
    h.saved.start
  have := h.beginAt
  have := h.lower
  exact (Callee.Frame.footprint s h.layout).widen (by omega) (by omega)

theorem below : (physical (sp d)).toNat + 112 ≤ initStackPA.toNat + initStackSize := by
  rw [h.beginAt]
  exact Nat.add_le_add_left h.upper _

end Room

theorem pushAt (room : Room d) (stack : s.regs.get 2 = Stack.addr d) (space : Walk.StackSpace s.mem) :
    Early.run entryPC s prologue imageBank = some (savePC,pushed s d) := by
  have adjust : s.regs.get 2 + (-bytes).signExtend 64 = sp d := by
    rw [stack,show (-bytes).signExtend 64 = -BitVec.ofNat 64 112 by decide +kernel]
    exact Stack.minus room.lower
  exact Callee.Frame.run (by kernel_rfl) adjust space room.layout

theorem beforeRun (h : Ready b s a d r) :
    Early.run entryPC s before imageBank = some (levelPC,loaded s d a r) := by
  refine Early.run_chain (pushAt h.room h.stack h.space) ?_
  apply Instruction.link (ops := rv_ops% save) (by kernel_rfl)
  erw [PadIntegral.move r.low (by exact h.low),PadIntegral.move (Slot.va a 0) (by exact h.node)]
  rfl

theorem levelPush {l : BitVec 8} (room : Room d) (frame : Slot.Frame b a)
    (level : Word s.mem (Slot.pa b a 0 + 3) 1 l) (p : Plan b) :
    Word (pushed s d).mem (Slot.pa b a 0 + 3) 1 l := by
  have addr : (Slot.pa b a 0 + 3).toNat = (Slot.pa b a 0).toNat + 3 :=
    Slot.fieldNat (i := 3) (frame.paAligned p 0 (by decide)) (by decide)
  have after := Nat.le_trans Cursor.Dfs.Root.stackBelow (frame.afterDataAt p 0 (by decide))
  exact (room.pushEdit s).keep level (.inl (Nat.le_trans room.below (by omega)))

theorem levelAfter (h : Ready b s a d r) (p : Plan b) :
    Word (pushed s d).mem (Slot.pa b a 0 + 3) 1 r.depth.level :=
  levelPush h.room h.frame h.level p

end M0.Runtime.Kspace.Table.DirectMap.Release.Enter
