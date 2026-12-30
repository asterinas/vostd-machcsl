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

def probeExit (short : Bool) := if short then lessPC else alignPC

theorem levelRun (tag : s.regs.get 11 = l.tag) :
    Early.run levelPC s level imageBank = some (shiftPC,testing s l) := by
  have mul : s.regs.get 11 <<< 3 = l.tag <<< 3 := by rw [tag]
  have sum : (l.tag <<< 3) + s.regs.get 11 = l.factor := by rw [tag]; rfl
  apply Instruction.link (ops := rv_ops% level) (by kernel_rfl)
  erw [Segment.shl (l.tag <<< 3) (by exact mul),Segment.add l.factor (by exact sum),
    Steps.addi l.arg,Pool.Transfer.Caller.andi l.count (by rfl)]
  rfl

theorem compareRun {short : Bool} (size : s.regs.get 19 = limit)
    (word : s.regs.get 12 = l.word) (count : s.regs.get 14 = l.count)
    (lt : limit.ult l.word = short) :
    Early.run comparePC s compareSize imageBank = some (probeExit short,compared s short) := by
  have live : (if (s.regs.get 14).ult 52 then 1 else 0 : PAddr) = 1 := by
    rw [count,l.allowed]; rfl
  have bit : (if (s.regs.get 19).ult (s.regs.get 12) then 1 else 0 : PAddr) = flag short := by
    rw [size,word,lt]; rfl
  have dest : bcond .BNE (flag short) 0 = short := by cases short <;> decide +kernel
  have zero : (0 : PAddr) ||| flag short = flag short := by cases short <;> decide +kernel
  apply Instruction.link (ops := rv_ops% compareSize) (by kernel_rfl)
  erw [Steps.alu 1 (by exact live),Steps.alu (flag short) (by exact bit),Steps.alu 0 (by
      exact (show ((1 : PAddr) ^^^ 1) = 0 by decide +kernel)),
    core 14 (flag short) (by
      simp only [Action.compute,checkedWrite,applyWord_eq]
      simp +decide only [RegMap.get,RegMap.set,ite_true,ite_false,zero]
      rfl),
    branch (dest := lessPC) short (by decide +kernel) (by exact dest) (by kernel_rfl)]
  cases short <;> rfl

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K)
include hc image access

theorem probePath {short : Bool} (tag : s.regs.get 11 = l.tag)
    (stride : s.regs.get 21 = 4096) (size : s.regs.get 19 = limit) (lt : limit.ult l.word = short) :
    Binary.path phys K cpu cfg levelPC (s.own cpu) probe (probeExit short)
      ((compared (compareInput s l) short).own cpu) := by
  have init := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (levelRun tag)
  have dyn := Buddy.shiftAt cpu hc access shiftPC 12 21 12 shift (s := testing s l)
    (v := l.word) (by
      change s.regs.get 21 <<< Sail.BitVec.extractLsb l.arg 5 0 = _
      rw [stride]; exact l.stride)
  have cmp := Early.run_pathWith image cpu cfg hc access _ _ _ _ _
    (compareRun (s := compareInput s l) (l := l) size rfl rfl lt)
  exact (init.append dyn).append cmp

end M0.Runtime.Kspace.Table.DirectMap
