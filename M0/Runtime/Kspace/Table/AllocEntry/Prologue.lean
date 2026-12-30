import M0.Runtime.Kspace.Table.AllocEntry.Layout
import M0.Runtime.Metadata.Steps
import M0.Code.Project
import M0.Runtime.Kspace.Pool.Transfer.Caller.Large

/-! Save the incoming registers, read the parent reference and split
at both of the early-return tests. No allocator data is assumed here. -/
namespace M0.Runtime.Kspace.Table.AllocEntry
open MachCSL LeanRV64D M0.Early M0.Bare Allocation Metadata Metadata.Borrow
open PadIntegral (literal load branch move)

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

variable {b : BootConfig} {s : State} {root value : PAddr} {d idx : Nat} {l : BitVec 8}

def pushed (s : State) (d : Nat) : State :=
  ⟨s.regs.set 2 (Stack.addr d),install s.mem (spills d s.regs)⟩

/-- The descriptor may live in a separate guard array. The only stack
layout constraint is that all three reads survive the callee's spills. -/
structure Indirect (b : BootConfig) (s : State) (root : PAddr) (d : Nat)
    (argPtr refPtr value : PAddr) (l : BitVec 8) : Prop where
  stack : s.regs.get 2 = top d
  arg : s.regs.get 10 = argPtr
  room : Room d
  space : Walk.StackSpace s.mem
  frame : Slot.Frame b root
  level : Report.Word s.mem (Slot.pa b root 0 + 3) 1 l
  parent : PadIntegral.Read imageBank (pushed s d).mem argPtr 8 refPtr
  desc : PadIntegral.Read imageBank (pushed s d).mem refPtr 8 (Slot.va root 0)
  pte : PadIntegral.Read imageBank (pushed s d).mem (argPtr+8) 8 value

theorem Ready.indirect (h : Ready b s root d idx value l) :
    Indirect b s root d (top d+8) (top d) value l := by
  obtain ⟨desc,parent,pte,_⟩ := words (t := pushed s d) h (h.room.writes s)
  refine ⟨h.input.stack,h.input.arg,h.room,h.space,h.frame,h.level,parent,desc,?_⟩
  rw [BitVec.add_assoc]
  exact pte

variable {argPtr refPtr : PAddr}

def loaded (s : State) (d : Nat) (root : PAddr)
    (argPtr : PAddr := top d+8) (refPtr : PAddr := top d) :=
  (((pushed s d).set 8 argPtr).set 20 refPtr).set 10 (Slot.va root 0)

def checked (s : State) (d : Nat) (root : PAddr) (l : BitVec 8)
    (argPtr : PAddr := top d+8) (refPtr : PAddr := top d) :=
  (((loaded s d root argPtr refPtr).set 21 (l.setWidth 64)).set 10 1).set 9 0

def tested (s : State) (d : Nat) (root : PAddr) (l : BitVec 8) (value : PAddr)
    (argPtr : PAddr := top d+8) (refPtr : PAddr := top d) :=
  ((checked s d root l argPtr refPtr).set 10 value).set 10 (value &&& 1)

private def saveOps : List Instruction :=
  ⟨entry,entry+2,.core (.simple (.addi 2 2 (-96)))⟩ :: storeOps (entry+2) slots

theorem pushRun (h : Indirect b s root d argPtr refPtr value l) :
    Early.run entry s (prologue ++ args) imageBank = some (levelPC,loaded s d root argPtr refPtr) := by
  have cells := StackStores.ready (spills d s.regs) h.space h.room.area.ready
  have adjust : s.regs.get 2 + (-96) = Stack.addr d := by
    rw [h.stack,top,← Stack.plus,BitVec.add_assoc]
    exact BitVec.add_zero _
  have store : Early.run entry s prologue imageBank = some (argsPC,pushed s d) := by
    apply Instruction.link (ops := saveOps) (by kernel_rfl)
    unfold saveOps
    rw [← List.append_nil (storeOps (entry+2) slots)]
    unfold spills at cells
    erw [PadIntegral.adjust (Stack.addr d) (by exact adjust)]
    rw [Borrow.push (ops := []) (pc := entry + 2) cells]
    kernel_rfl
  apply run_chain store
  apply Instruction.link (ops := rv_ops% args) (by kernel_rfl)
  unfold pushed
  erw [move argPtr (by exact h.arg),load (op := .ld) h.parent
    (by change s.regs.get 10 + 0 = _; rw [h.arg]; exact BitVec.add_zero _),
    load (op := .ld) h.desc (by exact BitVec.add_zero _)]
  rfl

private theorem compareLevel (l : BitVec 8) : bcond .BEQ (l.setWidth 64) 1 = decide (l = 1) := by
    change ((l.setWidth 64) == (1 : PAddr)) = _
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq,decide_eq_true_eq]
    by_cases eq : l = 1
    · rw [eq]; exact ⟨fun _ => rfl, fun _ => rfl⟩
    have ne : l.setWidth 64 ≠ 1 := by
      intro bad
      have low := congrArg BitVec.toNat bad
      rw [BitVec.toNat_setWidth] at low
      change l.toNat % 2^64 = 1 at low
      apply eq
      apply BitVec.eq_of_toNat_eq
      change l.toNat = 1
      omega
    exact ⟨fun h => (ne h).elim,fun h => (eq h).elim⟩

theorem checkRun (z : State) (l : BitVec 8) :
    Early.run checkPC (z.set 21 (l.setWidth 64)) check imageBank =
      some ((if decide (l = 1) then leavePC else presentPC),
        ((z.set 21 (l.setWidth 64)).set 10 1).set 9 0) := by
  apply Instruction.link (ops := rv_ops% check) (by kernel_rfl)
  erw [literal 1,literal 0,branch (dest := leavePC) (decide (l = 1)) (by decide +kernel)
    (by exact compareLevel l) (by kernel_rfl)]
  rfl

theorem presentRun (h : Indirect b s root d argPtr refPtr value l) :
    Early.run presentPC (checked s d root l argPtr refPtr) present imageBank =
      some ((if value &&& 1 = 0 then allocatePC else leavePC),tested s d root l value argPtr refPtr) := by
  have cmp : bcond .BNE (value &&& 1) 0 = decide (value &&& 1 ≠ 0) := by
    apply Bool.eq_iff_iff.mpr
    rw [bcond,bne_iff_ne,decide_eq_true_eq]
  apply Instruction.link (ops := rv_ops% present) (by kernel_rfl)
  unfold checked
  erw [load (op := .ld) h.pte (by rfl),
    Pool.Transfer.Caller.andi (value &&& 1) (by rfl),branch (dest := leavePC) (decide (value &&& 1 ≠ 0))
      (by decide +kernel) (by exact cmp) (by kernel_rfl)]
  simp only [decide_eq_true_eq,Ne,ite_not]
  rfl

end M0.Runtime.Kspace.Table.AllocEntry
