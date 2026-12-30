import M0.Code.Project
import M0.Runtime.Kspace.Pool.Finish.At
import M0.Runtime.Metadata.Scan.Route
import M0.Runtime.Metadata.Steps

/-! The same-order path computes a physical address. After a split the
address is already live and the set pointer is reloaded from the stack.
Both paths subtract the size of the requested order, independently of
the order of the original bucket. -/
namespace M0.Runtime.Kspace.Pool.Finish.At
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open PadIntegral (Read core)
open Detach (Target)

set_option maxRecDepth 65536
set_option maxHeartbeats 2200000

variable {b : BootConfig} {s : State} {a sp total base : PAddr} {req : Nat} {split : Bool}

def chosen (s : State) (a base : PAddr) := (s.set 19 a).set 10 base
def loaded (s : State) (a total base : PAddr) := ((chosen s a base).set 12 total).set 11 (-4096)
def shifted (s : State) (req : Nat) (a total base : PAddr) :=
  (loaded s a total base).set 11 (-Buddy.size req)

variable (src : Target)

def debited (s : State) (req : Nat) (a total base : PAddr) : State :=
  let r := (shifted s req a total base).regs
  ⟨r.set 11 (total - Buddy.size req),
    put (Insertion.totalPA base (cap src)) 8 (total - Buddy.size req) s.mem⟩

def cleared (b : BootConfig) (s : State) (req : Nat) (a total base : PAddr) : State :=
  let t := debited src s req a total base
  ⟨t.regs,put (Slot.pa b a 5) 8 0 t.mem⟩

def called (b : BootConfig) (s : State) (req : Nat) (a total base : PAddr) :=
  let t := (cleared src b s req a total base).set 10 (Unused.cursor a)
  (t.set 1 (PcRel.upper (upperPC src) KA.dropLast)).set 1 (exitPC src)

theorem chooseRun (h : Ready b s split req a sp total base (cap src)) :
    Route (exactPath src ++ splitPath src) (entry src split) s (debitPC src) (chosen s a base) := by
  cases split with
  | false =>
    obtain ⟨address,set⟩ := h.branch
    apply Route.left
    apply Route.exactRun
    cases src
    case' shared =>
      apply Instruction.link (ops := rv_ops% (exactPath .shared)) (by kernel_rfl)
      erw [Segment.add a (by exact address),Steps.jump (debitPC .shared) (by kernel_rfl)]
    case' hart =>
      apply Instruction.link (ops := rv_ops% (exactPath .hart)) (by kernel_rfl)
      erw [Segment.add a (by exact address),Steps.jump (debitPC .hart) (by kernel_rfl)]
    all_goals
      have pos : (s.regs.set 19 a).get 10 = base := set
      unfold chosen State.set
      rw [set_known _ _ _ pos]
      rfl
  | true =>
    obtain ⟨address,read⟩ := h.branch
    apply Route.right
    apply Route.exactRun
    cases src
    case' shared => apply Instruction.link (ops := rv_ops% (splitPath .shared)) (by kernel_rfl)
    case' hart => apply Instruction.link (ops := rv_ops% (splitPath .hart)) (by kernel_rfl)
    all_goals
      erw [PadIntegral.load (op := .ld) read (by exact congrArg (· + 8) h.spAt)]
      unfold chosen State.set
      rw [set_known _ _ _ address]
      rfl

theorem readRun (l : Insertion.Table base (cap src)) (h : Ready b s split req a sp total base (cap src)) :
    Early.run (debitPC src) (chosen s a base) (readTotal src) imageBank =
      some (shiftPC src,loaded s a total base) := by
  have value : Read imageBank s.mem (Insertion.totalVA base (cap src)) 8 total := ⟨l.total,h.amount⟩
  cases src
  case' shared => apply Instruction.link (ops := rv_ops% (readTotal .shared)) (by kernel_rfl)
  case' hart => apply Instruction.link (ops := rv_ops% (readTotal .hart)) (by kernel_rfl)
  all_goals
    unfold chosen State.set
    erw [PadIntegral.load (op := .ld) value,core 11 (-4096)]
    rfl

theorem shiftAmount (h : Ready b s split req a sp total base (cap src)) :
    let r := (loaded s a total base).regs
    r.get 11 <<< Sail.BitVec.extractLsb (r.get 9) 5 0 = -Buddy.size req := by
  change (-4096 : PAddr) <<< Sail.BitVec.extractLsb (s.regs.get 9) 5 0 = _
  rw [h.requested]
  exact (by decide +kernel : ∀ i : Fin 32,
    (-4096 : PAddr) <<< Sail.BitVec.extractLsb (BitVec.ofNat 64 i.val) 5 0 = -Buddy.size i.val)
      ⟨req,h.small⟩

theorem commitRun (l : Insertion.Table base (cap src)) (h : Ready b s split req a sp total base (cap src)) :
    Early.run (sumPC src) (shifted s req a total base) (commit src) imageBank =
      some (clearPC src,debited src s req a total base) := by
  have add : -Buddy.size req + total = total - Buddy.size req := by
    rw [BitVec.add_comm,BitVec.sub_eq_add_neg]
  cases src
  case' shared => apply Instruction.link (ops := rv_ops% (commit .shared)) (by kernel_rfl)
  case' hart => apply Instruction.link (ops := rv_ops% (commit .hart)) (by kernel_rfl)
  all_goals
    unfold shifted State.set
    erw [Segment.add (total - Buddy.size req) (by exact add),
      Segment.store (op := .sd) l.total ⟨_,h.amount⟩ (total - Buddy.size req)]
    rfl

theorem callRun (h : Ready b s split req a sp total base (cap src)) :
    Early.run (callPC src) (cleared src b s req a total base) (call src) imageBank =
      some (KA.dropLast,called src b s req a total base) := by
  cases src
  case' shared => apply Instruction.link (ops := rv_ops% (call .shared)) (by kernel_rfl)
  case' hart => apply Instruction.link (ops := rv_ops% (call .hart)) (by kernel_rfl)
  all_goals
    unfold cleared
    erw [PadIntegral.move (Unused.cursor a) (by exact h.cursor)]
    kernel_rfl

end M0.Runtime.Kspace.Pool.Finish.At
