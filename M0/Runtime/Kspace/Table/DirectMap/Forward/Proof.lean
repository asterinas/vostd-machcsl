import M0.Runtime.Kspace.Table.DirectMap.Forward.Spec

/-! Check the level test, derive the page stride and compute the
next page boundary with RV64 modular address arithmetic. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Forward
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open PadIntegral (Read)
open Cursor.Dfs.Start (Depth)

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

variable {s t : State} {base sp start : PAddr} {l : Page} {g : Depth}

open PadIntegral (branch literal)

def pushed (s : State) (sp : PAddr) : State :=
  ⟨s.regs.set 2 (sp + (-16)),put (physical (sp + (-8))) 8 (s.regs.get 1) s.mem⟩

def sized (s : State) (l : Page) :=
  let t := (s.set 13 52).set 15 l.tag
  let t := (t.set 12 (l.tag <<< 3)).set 12 l.factor
  (t.set 11 l.arg).set 11 l.count

def loaded (s : State) (start : PAddr) (l : Depth) :=
  ((s.set 14 start).set 16 4096).set 13 l.tag

def prepared (s : State) (sp start : PAddr) (l : Page) (g : Depth) :=
  loaded (sized (pushed s sp) l) start g

def shifted (s : State) (sp start : PAddr) (l : Page) (g : Depth) :=
  (prepared s sp start l g).set 11 l.word

def aligned (s : State) (sp start : PAddr) (l : Page) (g : Depth) :=
  let t := (shifted s sp start l g).set 16 (0 - l.word)
  (t.set 14 (start &&& (0 - l.word))).set 11 (advanceAt start l)

theorem edits (s : State) (sp : PAddr) :
    Writes s.mem (pushed s sp).mem (physical (sp + (-8))) 8 :=
  Writes.store s.mem _ 8 (s.regs.get 1)

theorem pushRun (h : ReadyAt s base sp start l g) :
    Early.run entry s push imageBank = some (sizePC,pushed s sp) := by
  have ptr : sp + (-16) + 8 = sp + (-8) := by rw [BitVec.add_assoc]; rfl
  apply Instruction.link (ops := rv_ops% push) (by kernel_rfl)
  erw [PadIntegral.adjust (sp + (-16)) (by exact congrArg (· + (-16)) h.stack),
    Segment.store (op := .sd) (va := sp + (-8)) h.ok h.free (s.regs.get 1)
      (by exact ptr) (by kernel_rfl)]
  rfl

theorem sizeRun (cursor : s.regs.get 10 = base)
    (level : Read imageBank s.mem (base + 104) 1 l.level) :
    Early.run sizePC s sizeSites imageBank = some (loadPC,sized s l) := by
  have ok : bcond .BGEU l.count 52 = false := by
    cases l with
    | base => decide +kernel
    | large d => exact d.allowed.2
  apply Instruction.link (ops := rv_ops% sizeSites) (by kernel_rfl)
  erw [literal 52,PadIntegral.load (op := .lbu) level (by exact congrArg (· + 104) cursor),
    Segment.shl (l.tag <<< 3),Segment.add l.factor,Steps.addi l.arg,
    Pool.Transfer.Caller.andi l.count (by rfl),
    branch (dest := panicPC) false (by decide +kernel) (by exact ok) (by kernel_rfl)]
  rfl

theorem loadRun (cursor : s.regs.get 10 = base) (value : Read imageBank s.mem (base + 80) 8 start)
    (level : Read imageBank s.mem (base + 105) 1 g.level) :
    Early.run loadPC s load imageBank = some (shiftPC,loaded s start g) := by
  apply Instruction.link (ops := rv_ops% load) (by kernel_rfl)
  erw [PadIntegral.load (op := .ld) value (by exact congrArg (· + 80) cursor),
    PadIntegral.core 16 4096,PadIntegral.load (op := .lbu) level (by exact congrArg (· + 105) cursor)]
  rfl

theorem prepareRun (h : ReadyAt s base sp start l g) :
    Early.run entry s before imageBank = some (shiftPC,prepared s sp start l g) := by
  have write := edits s sp
  have tag := write.keep h.level.2 (.inl (Nat.le_trans h.below h.low))
  have cur := write.keep h.current.2 (.inl (Nat.le_trans h.below h.high))
  have value := write.keep h.value.2 (.inl h.below)
  have first := sizeRun (s := pushed s sp) (l := l) (base := base) h.cursor ⟨h.level.1,tag⟩
  have second := loadRun (s := sized (pushed s sp) l) (g := g) (base := base) (start := start)
    h.cursor ⟨h.value.1,value⟩ ⟨h.current.1,cur⟩
  exact Early.run_chain (Early.run_chain (pushRun h) first) second

theorem alignRun (s : State) (sp start : PAddr) (l : Page) (g : Depth)
    {jump : Bool} (ok : bcond .BGEU l.tag g.tag = jump) :
    Early.run alignPC (shifted s sp start l g) align imageBank =
      some (if jump then writePC else loopPC,aligned s sp start l g) := by
  apply Instruction.link (ops := rv_ops% align) (by kernel_rfl)
  erw [Steps.sub (0 - l.word) (by rfl),Segment.mask (start &&& (0 - l.word)) (by rfl),
    Segment.add (advanceAt start l),branch (dest := writePC) jump
      (by decide +kernel) (by exact ok) (by kernel_rfl)]
  cases jump <;> rfl

end M0.Runtime.Kspace.Table.DirectMap.Forward
