import M0.Runtime.Kspace.Table.DirectMap.Mapper
import M0.Runtime.Kspace.Table.DirectMap.Page
import M0.Runtime.Kspace.Table.DirectMap.Spec
import M0.Runtime.FrameAllocator.Buddy.Shift
import M0.Runtime.Kspace.Pool.Transfer.Caller.Large
import M0.Runtime.Metadata.Steps

/-! The instruction sequence computes a page size from a level.
This also handles the 4 KiB leaf when every larger candidate fails. -/
namespace M0.Runtime.Kspace.Table.DirectMap
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Pool.Transfer
open M0.Bare
open PadIntegral (Read)
open Iris
open Cursor.Dfs.Start (Depth)

set_option maxRecDepth 32768
set_option maxHeartbeats 2100000

variable {s t u : State} {d : Nat} {v w x y limit : PAddr} {l : Page}
open PadIntegral (core branch literal)

def testing (s : State) (l : Page) :=
  let t := ((s.set 12 (l.tag <<< 3)).set 12 l.factor).set 12 l.arg
  t.set 14 l.count

def compareInput (s : State) (l : Page) := (testing s l).set 12 l.word

def flag (short : Bool) : PAddr := if short then 1 else 0

def compared (s : State) (short : Bool) :=
  (((s.set 14 1).set 15 (flag short)).set 14 0).set 14 (flag short)

def probeExit (c : Mapper) (short : Bool) := if short then Mapper.lessPC c else Mapper.alignPC c

variable (c : Mapper)

theorem levelRun (tag : s.regs.get 11 = l.tag) :
    Early.run (Mapper.levelPC c) s (Mapper.level c) imageBank = some (Mapper.shiftPC c,testing s l) := by
  have mul : s.regs.get 11 <<< 3 = l.tag <<< 3 := by rw [tag]
  have sum : (l.tag <<< 3) + s.regs.get 11 = l.factor := by rw [tag]; rfl
  cases c
  case' linear => apply Instruction.link (ops := rv_ops% (Mapper.level .linear)) (by kernel_rfl)
  case' descriptors => apply Instruction.link (ops := rv_ops% (Mapper.level .descriptors)) (by kernel_rfl)
  case' kernel => apply Instruction.link (ops := rv_ops% (Mapper.level .kernel)) (by kernel_rfl)
  all_goals
    erw [Segment.shl (l.tag <<< 3) (by exact mul),Segment.add l.factor (by exact sum),
      Steps.addi l.arg,Pool.Transfer.Caller.andi l.count (by rfl)]
    rfl

theorem compareRun {short : Bool} (size : s.regs.get (Mapper.len c) = limit)
    (word : s.regs.get 12 = l.word) (count : s.regs.get 14 = l.count)
    (lt : limit.ult l.word = short) :
    Early.run (Mapper.comparePC c) s (Mapper.compareSize c) imageBank = some (probeExit c short,compared s short) := by
  have live : (if (s.regs.get 14).ult 52 then 1 else 0 : PAddr) = 1 := by
    rw [count,l.allowed]; rfl
  have bit : (if (s.regs.get (Mapper.len c)).ult (s.regs.get 12) then 1 else 0 : PAddr) = flag short := by
    rw [size,word,lt]; rfl
  have dest : bcond .BNE (flag short) 0 = short := by cases short <;> decide +kernel
  have zero : (0 : PAddr) ||| flag short = flag short := by cases short <;> decide +kernel
  cases c
  case' linear => apply Instruction.link (ops := rv_ops% (Mapper.compareSize .linear)) (by kernel_rfl)
  case' descriptors => apply Instruction.link (ops := rv_ops% (Mapper.compareSize .descriptors)) (by kernel_rfl)
  case' kernel => apply Instruction.link (ops := rv_ops% (Mapper.compareSize .kernel)) (by kernel_rfl)
  all_goals
    erw [Steps.alu 1 (by exact live),Steps.alu (flag short) (by exact bit),Steps.alu 0 (by
        exact (show ((1 : PAddr) ^^^ 1) = 0 by decide +kernel)),
      core 14 (flag short) (by
        simp only [Action.compute,checkedWrite,applyWord_eq]
        simp +decide only [RegMap.get,RegMap.set,ite_true,ite_false,zero]
        rfl)]
  case linear =>
    erw [branch (dest := Mapper.lessPC .linear) short (by decide +kernel) (by exact dest) (by kernel_rfl)]
    cases short <;> rfl
  case descriptors =>
    erw [branch (dest := Mapper.lessPC .descriptors) short (by decide +kernel) (by exact dest) (by kernel_rfl)]
    cases short <;> rfl
  case kernel =>
    erw [branch (dest := Mapper.lessPC .kernel) short (by decide +kernel) (by exact dest) (by kernel_rfl)]
    cases short <;> rfl

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K)
include hc image access

theorem probePath {short : Bool} (tag : s.regs.get 11 = l.tag)
    (stride : s.regs.get (Mapper.step c) = 4096) (size : s.regs.get (Mapper.len c) = limit) (lt : limit.ult l.word = short) :
    Binary.path phys K cpu cfg (Mapper.levelPC c) (s.own cpu) (Mapper.probe c) (probeExit c short)
      ((compared (compareInput s l) short).own cpu) := by
  have init := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (levelRun c tag)
  have dyn : Binary.path phys K cpu cfg (Mapper.shiftPC c) ((testing s l).own cpu)
      [(Mapper.shiftPC c,Mapper.shift c)] (Mapper.comparePC c) ((compareInput s l).own cpu) := by
    cases c
    · exact Buddy.shiftAt cpu hc access (Mapper.shiftPC .linear) 12 21 12 (Mapper.shift .linear)
        (s := testing s l) (v := l.word) (by
          change s.regs.get 21 <<< Sail.BitVec.extractLsb l.arg 5 0 = _
          rw [show s.regs.get 21 = 4096 from stride]; exact l.stride)
    exact Buddy.shiftAt cpu hc access (Mapper.shiftPC .descriptors) 12 19 12 (Mapper.shift .descriptors)
      (s := testing s l) (v := l.word) (by
        change s.regs.get 19 <<< Sail.BitVec.extractLsb l.arg 5 0 = _
        rw [show s.regs.get 19 = 4096 from stride]; exact l.stride)
    exact Buddy.shiftAt cpu hc access (Mapper.shiftPC .kernel) 12 19 12 (Mapper.shift .kernel)
      (s := testing s l) (v := l.word) (by
        change s.regs.get 19 <<< Sail.BitVec.extractLsb l.arg 5 0 = _
        rw [show s.regs.get 19 = 4096 from stride]; exact l.stride)
  have observed : (compareInput s l).regs.get (Mapper.len c) = limit := by cases c <;> exact size
  have cmp := Early.run_pathWith image cpu cfg hc access _ _ _ _ _
    (compareRun c (s := compareInput s l) (l := l) observed rfl rfl lt)
  exact (init.append dyn).append cmp

end M0.Runtime.Kspace.Table.DirectMap
