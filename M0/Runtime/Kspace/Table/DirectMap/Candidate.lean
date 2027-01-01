import M0.Runtime.Kspace.Table.DirectMap.Probe
import M0.Runtime.Kspace.Table.DirectMap.Choose.Spec

/-! Preserve the physical address and both loop counters across a
failed size test or a failed alignment test. The latter returns to
the same decrement instruction without executing the final jump. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Choose
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris
open Cursor.Dfs.Start (Depth)

set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

variable {s t : State} {d : Nat} {pa va n : PAddr} {l k q : Page}
open M0.Bare
open PadIntegral (core branch literal)

def choice (s : State) (pa va : PAddr) := (s.set 11 4).set 13 (va ||| pa)
def tested (s : State) (l : Page) (m : PAddr) := (s.set 14 (l.word + (-1))).set 14 m
def checking (c : Mapper) := (Mapper.align c).take 3

structure Candidate (c : Mapper) (s : State) (d : Nat) (pa va n : PAddr) (l : Page) : Prop
    extends ReadyAt c s d pa va n where
  level : s.regs.get 11 = l.tag
  base : s.regs.get 13 = va ||| pa

variable {c : Mapper}

theorem chooseRun (h : ReadyAt c s d pa va n) (nz : va ≠ 0) :
    Early.run (Mapper.choosePC c) s (Mapper.choose c) imageBank = some (Mapper.levelPC c,choice s pa va) := by
  have notZero : bcond .BEQ (s.regs.get (Mapper.virt c)) 0 = false := by
    rw [h.target]; simp [bcond]; exact nz
  have fields : s.regs.get (Mapper.virt c) ||| s.regs.get 10 = va ||| pa := by rw [h.target,h.address]
  cases c
  case' linear => apply Instruction.link (ops := rv_ops% (Mapper.choose .linear)) (by kernel_rfl)
  case' descriptors => apply Instruction.link (ops := rv_ops% (Mapper.choose .descriptors)) (by kernel_rfl)
  case' kernel => apply Instruction.link (ops := rv_ops% (Mapper.choose .kernel)) (by kernel_rfl)
  case' linear =>
    erw [literal 4,branch (dest := Mapper.wrapPC .linear) false (by decide +kernel)
      (by exact notZero) (by kernel_rfl)]
  case' descriptors =>
    erw [literal 4,branch (dest := Mapper.wrapPC .descriptors) false (by decide +kernel)
      (by exact notZero) (by kernel_rfl)]
  case' kernel =>
    erw [literal 4,branch (dest := Mapper.wrapPC .kernel) false (by decide +kernel)
      (by exact notZero) (by kernel_rfl)]
  all_goals
    erw [core 13 (va ||| pa) (by
      simp only [Action.compute,checkedWrite,applyWord_eq]
      simp +decide only [RegMap.get,RegMap.set,ite_true,ite_false]
      simp +decide only [RegMap.get,ite_false] at fields
      erw [fields]
      rfl)]
  case linear => erw [Steps.jump (Mapper.levelPC .linear)]; rfl
  case descriptors => erw [Steps.jump (Mapper.levelPC .descriptors)]; rfl
  case kernel => erw [Steps.jump (Mapper.levelPC .kernel)]; rfl

theorem chosen (h : ReadyAt c s d pa va n) : Candidate c (choice s pa va) d pa va n (.large .fourth) := by
  cases c <;> exact ⟨⟨h.room,h.space,h.stack,h.address,h.size,h.target,h.stride,h.flags,h.kind,h.present⟩,rfl,rfl⟩

theorem decrease (h : Candidate c s d pa va n l) (step : Down l k) :
    Early.run (Mapper.lessPC c) s (Mapper.less c) imageBank = some (Mapper.levelPC c,s.set 11 k.tag) := by
  have one : s.regs.get 11 + (-1) = k.tag := by rw [h.level,step.tag]
  cases c
  case' linear => apply Instruction.link (ops := rv_ops% (Mapper.less .linear)) (by kernel_rfl)
  case' descriptors => apply Instruction.link (ops := rv_ops% (Mapper.less .descriptors)) (by kernel_rfl)
  case' kernel => apply Instruction.link (ops := rv_ops% (Mapper.less .kernel)) (by kernel_rfl)
  all_goals
    erw [Steps.addi k.tag (by exact one)]
    rfl

theorem lowered (h : Candidate c s d pa va n l) (k : Page) :
    Candidate c (s.set 11 k.tag) d pa va n k := by
  cases c <;> exact ⟨⟨h.room,h.space,h.stack,h.address,h.size,h.target,h.stride,h.flags,h.kind,h.present⟩,rfl,h.base⟩

theorem preserved (h : Candidate c s d pa va n l) (short : Bool) :
    Candidate c (compared (compareInput s l) short) d pa va n l := by
  cases c <;> exact ⟨⟨h.room,h.space,h.stack,h.address,h.size,h.target,h.stride,h.flags,h.kind,h.present⟩,h.level,h.base⟩

theorem testedCandidate (h : Candidate c s d pa va n l) (m : PAddr) :
    Candidate c (tested s l m) d pa va n l := by
  cases c <;> exact ⟨⟨h.room,h.space,h.stack,h.address,h.size,h.target,h.stride,h.flags,h.kind,h.present⟩,h.level,h.base⟩

theorem alignRun (h : Candidate c s d pa va n l) (size : s.regs.get 12 = l.word)
    (aligned : l.mask pa va = 0) :
    Early.run (Mapper.alignPC c) s (Mapper.align c) imageBank = some (Mapper.advancePC c,tested s l 0) := by
  have ok : (l.word + (-1)) &&& s.regs.get 13 = 0 := by rw [h.base]; exact aligned
  cases c
  case' linear => apply Instruction.link (ops := rv_ops% (Mapper.align .linear)) (by kernel_rfl)
  case' descriptors => apply Instruction.link (ops := rv_ops% (Mapper.align .descriptors)) (by kernel_rfl)
  case' kernel => apply Instruction.link (ops := rv_ops% (Mapper.align .kernel)) (by kernel_rfl)
  all_goals
    erw [Steps.addi (l.word + (-1)) (by exact congrArg (· + (-1)) size),Segment.mask 0 (by exact ok)]
  case linear =>
    erw [branch (dest := Mapper.lessPC .linear) false (by decide +kernel)
        (by exact (show bcond .BNE 0 0 = false by rfl)) (by kernel_rfl),Steps.jump (Mapper.advancePC .linear)]
    rfl
  case descriptors =>
    erw [branch (dest := Mapper.lessPC .descriptors) false (by decide +kernel)
        (by exact (show bcond .BNE 0 0 = false by rfl)) (by kernel_rfl),Steps.jump (Mapper.advancePC .descriptors)]
    rfl
  case kernel =>
    erw [branch (dest := Mapper.lessPC .kernel) false (by decide +kernel)
        (by exact (show bcond .BNE 0 0 = false by rfl)) (by kernel_rfl),Steps.jump (Mapper.advancePC .kernel)]
    rfl

theorem missRun (h : Candidate c s d pa va n l) (size : s.regs.get 12 = l.word)
    (miss : l.mask pa va ≠ 0) :
    Early.run (Mapper.alignPC c) s (checking c) imageBank = some (Mapper.lessPC c,tested s l (l.mask pa va)) := by
  have eq : (l.word + (-1)) &&& s.regs.get 13 = l.mask pa va := by rw [h.base]; rfl
  have taken : bcond .BNE (l.mask pa va) 0 = true := by
    simp [bcond]; exact miss
  cases c
  case' linear => apply Instruction.link (ops := rv_ops% (checking .linear)) (by kernel_rfl)
  case' descriptors => apply Instruction.link (ops := rv_ops% (checking .descriptors)) (by kernel_rfl)
  case' kernel => apply Instruction.link (ops := rv_ops% (checking .kernel)) (by kernel_rfl)
  all_goals
    erw [Steps.addi (l.word + (-1)) (by exact congrArg (· + (-1)) size),
      Segment.mask (l.mask pa va) (by exact eq)]
  case linear =>
    erw [branch (dest := Mapper.lessPC .linear) true (by decide +kernel) (by exact taken) (by kernel_rfl)]
    rfl
  case descriptors =>
    erw [branch (dest := Mapper.lessPC .descriptors) true (by decide +kernel) (by exact taken) (by kernel_rfl)]
    rfl
  case kernel =>
    erw [branch (dest := Mapper.lessPC .kernel) true (by decide +kernel) (by exact taken) (by kernel_rfl)]
    rfl

theorem readyToMap (h : Candidate c s d pa va n l) (size : s.regs.get 12 = l.word) :
    Invoke.Next.ReadyAt c (tested s l 0) d pa va n l := by
  cases c <;> exact ⟨h.room,h.space,h.stack,h.address,h.level,size,h.size,h.target,h.flags,h.kind,h.present,h.stride⟩

end M0.Runtime.Kspace.Table.DirectMap.Choose
