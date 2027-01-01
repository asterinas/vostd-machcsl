import M0.Runtime.Kspace.Table.DirectMap.Forward.Boundary.Spec
import M0.Runtime.Kspace.Table.DirectMap.Forward.Inside.Proof

/-! After an index wraps, clear the current guard and raise the
level. The pop loop can start at either level without re-running the
page-size calculation or changing the already advanced position. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Forward.Boundary
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open PadIntegral (Read)

set_option maxRecDepth 65536
set_option maxHeartbeats 2600000

variable {s t u : State} {base sp start : PAddr} {l g : Page}

theorem Allowed.cases (h : Allowed l g) :
    (l = .base ∧ g = .large .second) ∨ (l = .base ∧ g = .large .third) ∨
    (l = .large .second ∧ g = .large .third) := by
  cases l with
  | base =>
    rcases h with h|h
    · exact .inl ⟨rfl,h⟩
    exact .inr (.inl ⟨rfl,h⟩)
  | large d =>
    cases d with
    | second => exact .inr (.inr ⟨rfl,h⟩)
    | _ => exact False.elim h

def repeatTest (l g : Page) := decide ((parent l).tag ≠ g.tag)
def nextPC (l g : Page) := if repeatTest l g then Inside.checkPC else writePC

abbrev atPop (s : State) (base sp start : PAddr) (l g : Page) :=
  Inside.probed (aligned s sp start l g) base start l g

def cleared (s : State) (base : PAddr) (l : Page) : State :=
  ⟨(s.regs.set 13 (l.tag + 1 + (-2))).set 13 1,put (physical (guardAddr base l)) 8 0 s.mem⟩

def raised (s : State) (base : PAddr) (l g : Page) : State :=
  let r := (s.regs.set 15 (l.tag + 1 + 1)).set 13 (0 - g.tag + (l.tag + 1 + 1))
  ⟨(r.set 12 (l.factor + 3 + 9)).set 16 (guardAddr base l + 16),
    put (physical (base+104)) 1 (parent l).level s.mem⟩

abbrev popped (s : State) (base : PAddr) (l g : Page) :=
  raised (cleared s base l) base l g

abbrev afterPop (s : State) (base sp start : PAddr) (l g : Page) :=
  popped (atPop s base sp start l g) base l g

structure AtGuard (s : State) (base : PAddr) (l g : Page) : Prop where
  guard : Allowed l g
  cursor : s.regs.get 10 = base
  shift : s.regs.get 12 = l.factor + 3
  high : s.regs.get 14 = 0 - g.tag
  level : s.regs.get 15 = l.tag + 1
  ptr : s.regs.get 16 = guardAddr base l
  max : s.regs.get 17 = 3
  one : s.regs.get 5 = 1
  active : Read imageBank s.mem (guardAddr base l) 8 1
  rank : Read imageBank s.mem (base + 104) 1 l.level

theorem toPop (h : Forward.ReadyAt s base sp start l g) (guard : Allowed l g)
    (edge : Inside.index l start = 0) :
    Early.run alignPC (shifted s sp start l g) (align ++ probe) imageBank =
      some (popPC,atPop s base sp start l g) := by
  have lower : bcond .BGEU l.tag g.tag = false := by
    rcases guard.cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
  have test := Inside.probeRunAt (s := aligned s sp start l g) (l := l) (g := g)
    (base := base) (start := start) (jump := false) h.cursor rfl rfl rfl rfl
    (by rw [edge]; decide +kernel)
  exact Early.run_chain (alignRun s sp start l g lower) test

theorem primed (h : Forward.ReadyAt s base sp start l g) (guard : Allowed l g)
    (active : Read imageBank s.mem (guardAddr base l) 8 1)
    (low : (physical (sp + (-8))).toNat + 8 ≤ (physical (guardAddr base l)).toNat) :
    AtGuard (atPop s base sp start l g) base l g := by
  have write := edits s sp
  refine ⟨guard,h.cursor,rfl,rfl,rfl,?_,rfl,rfl,
    ⟨active.1,write.keep active.2 (.inl low)⟩,
    ⟨h.level.1,write.keep h.level.2 (.inl (Nat.le_trans h.below h.low))⟩⟩
  change (l.tag <<< 4) + base + (-16) = guardAddr base l
  rw [BitVec.add_comm _ base,BitVec.add_assoc]
  rcases guard.cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact BitVec.add_zero _
  · exact BitVec.add_zero _
  rfl

theorem clearRun (h : AtGuard s base l g) :
    Early.run popPC s clear imageBank = some (levelPC,cleared s base l) := by
  have check : bcond .BLTU (s.regs.get 17) (l.tag + 1 + (-2)) = false := by
    rw [h.max]
    rcases h.guard.cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
  have ptr : s.regs.get 16 + 0 = guardAddr base l := (BitVec.add_zero _).trans h.ptr
  apply Instruction.link (ops := rv_ops% clear) (by kernel_rfl)
  erw [Steps.addi (l.tag + 1 + (-2)) (by exact congrArg (· + (-2)) h.level),
    PadIntegral.branch (dest := boundsPC) false (by decide +kernel) (by exact check) (by kernel_rfl),
    PadIntegral.load (op := .ld) h.active (by exact ptr),
    Segment.store (op := .sd) (va := guardAddr base l) h.active.1 ⟨_,h.active.2⟩ 0
      (by exact ptr) (by kernel_rfl),
    PadIntegral.branch (dest := missingPC) false (by decide +kernel) (by kernel_rfl) (by kernel_rfl)]
  rfl

theorem raiseRun (h : AtGuard s base l g) :
    Early.run levelPC (cleared s base l) raise imageBank =
      some (nextPC l g,popped s base l g) := by
  have tag := Writes.store s.mem (physical (guardAddr base l)) 8 0
  have slot := tag.has ⟨_,h.rank.2⟩
  have take : bcond .BNE (0 - g.tag + (l.tag + 1 + 1)) (s.regs.get 5) = repeatTest l g := by
    rw [h.one]
    rcases h.guard.cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
  have level : Store.value .sb (s.regs.get 15) = (parent l).level := by
    rw [h.level]
    rcases h.guard.cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl
  apply Instruction.link (ops := rv_ops% raise) (by kernel_rfl)
  erw [Segment.store (op := .sb) (va := base+104) h.rank.1 slot (parent l).level
      (by exact congrArg (· + 104) h.cursor) (by exact level),
    Steps.addi (l.tag + 1 + 1) (by exact congrArg (· + 1) h.level),
    Segment.add (0 - g.tag + (l.tag + 1 + 1)) (by exact congrArg (· + (l.tag + 1 + 1)) h.high),
    Steps.addi (l.factor + 3 + 9) (by exact congrArg (· + 9) h.shift),
    Steps.addi (guardAddr base l + 16) (by exact congrArg (· + 16) h.ptr),
    PadIntegral.branch (dest := Inside.checkPC) (repeatTest l g) (by decide +kernel)
      (by exact take) (by kernel_rfl)]
  rcases h.guard.cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl

theorem popRun (h : AtGuard s base l g) :
    Early.run popPC s (clear ++ raise) imageBank = some (nextPC l g,popped s base l g) :=
  Early.run_chain (clearRun h) (raiseRun h)

end M0.Runtime.Kspace.Table.DirectMap.Forward.Boundary
