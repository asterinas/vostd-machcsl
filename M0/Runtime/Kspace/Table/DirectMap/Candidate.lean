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
def checking := align.take 3

structure Candidate (s : State) (d : Nat) (pa va n : PAddr) (l : Page) : Prop
    extends Ready s d pa va n where
  level : s.regs.get 11 = l.tag
  base : s.regs.get 13 = va ||| pa

theorem chooseRun (h : Ready s d pa va n) (nz : va ≠ 0) :
    Early.run choosePC s choose imageBank = some (levelPC,choice s pa va) := by
  have notZero : bcond .BEQ (s.regs.get 20) 0 = false := by
    rw [h.target]; simp [bcond]; exact nz
  have fields : s.regs.get 20 ||| s.regs.get 10 = va ||| pa := by rw [h.target,h.address]
  apply Instruction.link (ops := rv_ops% choose) (by kernel_rfl)
  erw [literal 4,branch (dest := wrapPC) false (by decide +kernel)
    (by exact notZero) (by kernel_rfl),core 13 (va ||| pa) (by
      simp only [Action.compute,checkedWrite,applyWord_eq]
      simp +decide only [RegMap.get,RegMap.set,ite_true,ite_false]
      simp +decide only [RegMap.get,ite_false] at fields
      erw [fields]
      rfl),Steps.jump levelPC]
  rfl

theorem chosen (h : Ready s d pa va n) : Candidate (choice s pa va) d pa va n (.large .fourth) :=
  ⟨⟨h.room,h.space,h.stack,h.address,h.size,h.target,h.stride,h.flags,h.kind,h.present⟩,rfl,rfl⟩

theorem decrease (h : Candidate s d pa va n l) (step : Down l k) :
    Early.run lessPC s less imageBank = some (levelPC,s.set 11 k.tag) := by
  have one : s.regs.get 11 + (-1) = k.tag := by rw [h.level,step.tag]
  apply Instruction.link (ops := rv_ops% less) (by kernel_rfl)
  erw [Steps.addi k.tag (by exact one)]
  rfl

theorem lowered (h : Candidate s d pa va n l) (k : Page) :
    Candidate (s.set 11 k.tag) d pa va n k :=
  ⟨⟨h.room,h.space,h.stack,h.address,h.size,h.target,h.stride,h.flags,h.kind,h.present⟩,rfl,h.base⟩

theorem preserved (h : Candidate s d pa va n l) (short : Bool) :
    Candidate (compared (compareInput s l) short) d pa va n l :=
  ⟨⟨h.room,h.space,h.stack,h.address,h.size,h.target,h.stride,h.flags,h.kind,h.present⟩,h.level,h.base⟩

theorem testedCandidate (h : Candidate s d pa va n l) (m : PAddr) :
    Candidate (tested s l m) d pa va n l :=
  ⟨⟨h.room,h.space,h.stack,h.address,h.size,h.target,h.stride,h.flags,h.kind,h.present⟩,h.level,h.base⟩

theorem alignRun (h : Candidate s d pa va n l) (size : s.regs.get 12 = l.word)
    (aligned : l.mask pa va = 0) :
    Early.run alignPC s align imageBank = some (advancePC,tested s l 0) := by
  have ok : (l.word + (-1)) &&& s.regs.get 13 = 0 := by rw [h.base]; exact aligned
  apply Instruction.link (ops := rv_ops% align) (by kernel_rfl)
  erw [Steps.addi (l.word + (-1)) (by exact congrArg (· + (-1)) size),Segment.mask 0 (by exact ok),
    branch (dest := lessPC) false (by decide +kernel)
      (by exact (show bcond .BNE 0 0 = false by rfl)) (by kernel_rfl),Steps.jump advancePC]
  rfl

theorem missRun (h : Candidate s d pa va n l) (size : s.regs.get 12 = l.word)
    (miss : l.mask pa va ≠ 0) :
    Early.run alignPC s checking imageBank = some (lessPC,tested s l (l.mask pa va)) := by
  have eq : (l.word + (-1)) &&& s.regs.get 13 = l.mask pa va := by rw [h.base]; rfl
  have taken : bcond .BNE (l.mask pa va) 0 = true := by
    simp [bcond]; exact miss
  apply Instruction.link (ops := rv_ops% checking) (by kernel_rfl)
  erw [Steps.addi (l.word + (-1)) (by exact congrArg (· + (-1)) size),
    Segment.mask (l.mask pa va) (by exact eq),
    branch (dest := lessPC) true (by decide +kernel) (by exact taken) (by kernel_rfl)]
  rfl

theorem readyToMap (h : Candidate s d pa va n l) (size : s.regs.get 12 = l.word) :
    Invoke.Next.Ready (tested s l 0) d pa va n l :=
  ⟨h.room,h.space,h.stack,h.address,h.level,size,h.size,h.target,h.flags,h.kind,h.present,h.stride⟩

end M0.Runtime.Kspace.Table.DirectMap.Choose
