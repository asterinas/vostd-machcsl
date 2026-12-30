import M0.Runtime.Kspace.Table.DirectMap.Probe
import M0.Runtime.Kspace.Table.DirectMap.Invoke.Spec

/-! Start at the fourth level, retrying at the third level if
the remaining range is shorter. The first physical address is zero
and the high direct-map base is aligned for either choice. -/
namespace M0.Runtime.Kspace.Table.DirectMap
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Pool.Transfer
open PadIntegral (Read)
open Iris
open Cursor.Dfs.Start (Depth)

set_option maxRecDepth 32768
set_option maxHeartbeats 2100000

variable {s t u : State} {d : Nat} {v w x y limit : PAddr} {l : Depth}

open M0.Bare
open PadIntegral (core branch literal)

def choice (s : State) := (s.set 11 4).set 13 (direct 0)
def picked (s : State) (l : Depth) := (s.set 14 (l.word + (-1))).set 14 0

structure Candidate (s : State) (d : Nat) (limit : PAddr) (l : Depth) : Prop
    extends Begin s d limit where
  level : s.regs.get 11 = l.tag
  base : s.regs.get 13 = direct 0

theorem chooseRun (h : Begin s d limit) :
    Early.run choosePC s choose imageBank = some (levelPC,choice s) := by
  have notZero : bcond .BEQ (s.regs.get 20) 0 = false := by rw [h.target]; decide +kernel
  have fields : s.regs.get 20 ||| s.regs.get 10 = direct 0 := by rw [h.target,h.address]; decide +kernel
  apply Instruction.link (ops := rv_ops% choose) (by kernel_rfl)
  erw [literal 4,branch (dest := wrapPC) false (by decide +kernel)
    (by exact notZero) (by kernel_rfl),core 13 (direct 0) (by
      simp only [Action.compute,checkedWrite,applyWord_eq]
      simp +decide only [RegMap.get,RegMap.set,ite_true,ite_false]
      simp +decide only [RegMap.get,ite_false] at fields
      erw [fields]
      rfl),Steps.jump levelPC]
  rfl

theorem chosen (h : Begin s d limit) : Candidate (choice s) d limit .fourth :=
  ⟨⟨h.stack,h.space,h.size,h.target,h.stride,h.flags,h.kind,h.present,h.address⟩,rfl,rfl⟩

theorem decrease (h : Candidate s d limit .fourth) :
    Early.run lessPC s less imageBank = some (levelPC,s.set 11 3) := by
  have one : s.regs.get 11 + (-1) = 3 := by rw [h.level]; decide +kernel
  apply Instruction.link (ops := rv_ops% less) (by kernel_rfl)
  erw [Steps.addi 3 (by exact one)]
  rfl

theorem lowered (h : Candidate s d limit .fourth) : Candidate (s.set 11 3) d limit .third :=
  ⟨⟨h.stack,h.space,h.size,h.target,h.stride,h.flags,h.kind,h.present,h.address⟩,rfl,h.base⟩

theorem preserved (h : Candidate s d limit l) (short : Bool) :
    Candidate (compared (compareInput s l) short) d limit l :=
  ⟨⟨h.stack,h.space,h.size,h.target,h.stride,h.flags,h.kind,h.present,h.address⟩,h.level,h.base⟩

theorem alignRun (h : Candidate s d limit l) (size : s.regs.get 12 = l.word) :
    Early.run alignPC s align imageBank = some (advancePC,picked s l) := by
  have ok : (l.word + (-1)) &&& s.regs.get 13 = 0 := by rw [h.base]; cases l <;> decide +kernel
  apply Instruction.link (ops := rv_ops% align) (by kernel_rfl)
  erw [Steps.addi (l.word + (-1)) (by exact congrArg (· + (-1)) size),Segment.mask 0 (by exact ok),
    branch (dest := lessPC) false (by decide +kernel)
      (by exact (show bcond .BNE 0 0 = false by rfl)) (by kernel_rfl),Steps.jump advancePC]
  rfl

theorem readyToMap (h : Candidate s d limit l) (size : s.regs.get 12 = l.word)
    (room : Cursor.Room d) (range : Cursor.Range limit) (level : l = first limit) :
    Invoke.Ready (picked s l) d limit (first limit) := by
  rw [← level]
  exact ⟨level,room,range,h.space,h.stack,h.address,h.level,size,h.size,h.target,h.flags,h.kind,h.present⟩

end M0.Runtime.Kspace.Table.DirectMap
