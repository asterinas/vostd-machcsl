import MachCSL.WpBlock
import MachCSL.WpSmodeAtomic
import M0.Boot.Relocate
import M0.Boot.RustExec

/-! A checker for mapped supervisor blocks. Each supported case below
uses the decoded instruction from the fetch row. `recover` returns an
equality to that AST, so an unrecognized instruction cannot be ignored.
The path proof composes the corresponding MachCSL execution rules. -/

namespace M0.Mapped

open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare
open MachCSL.Block

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

/-- Supported straight-line steps. A taken branch is allowed as long
as its actual target agrees with the next row or the block exit. -/
inductive Action where
  | simple (op : Bare.Op)
  | andi (d s : Reg) (i : BitVec 12)
  | xor (d s t : Reg)
  | or (d s t : Reg)
  | jalr (d s : Reg) (i : BitVec 12)
  | ld (d s : Reg) (i : BitVec 12)
  | sd (s t : Reg) (i : BitVec 12)
  | fence (fm pred succ : BitVec 4) (s d : Reg)

def Action.ast : Action → instruction
  | .simple op => op.ast
  | .andi d s i => .ITYPE (i, .Regidx s, .Regidx d, .ANDI)
  | .xor d s t => .RTYPE (.Regidx t, .Regidx s, .Regidx d, .XOR)
  | .or d s t => .RTYPE (.Regidx t, .Regidx s, .Regidx d, .OR)
  | .jalr d s i => .JALR (i, .Regidx s, .Regidx d)
  | .ld d s i => .LOAD (i, .Regidx s, .Regidx d, false, 8)
  | .sd s t i => .STORE (i, .Regidx t, .Regidx s, 8)
  | .fence fm pred succ s d => .FENCE (fm, pred, succ, .Regidx s, .Regidx d)

def recover : (op : Bare.Op) → {a : Action // a.ast = op.ast}
  | .sd s t => ⟨.sd s t 0, rfl⟩
  | .explicit (.ITYPE (i, .Regidx s, .Regidx d, .ANDI)) => ⟨.andi d s i, rfl⟩
  | .explicit (.RTYPE (.Regidx t, .Regidx s, .Regidx d, .XOR)) => ⟨.xor d s t, rfl⟩
  | .explicit (.RTYPE (.Regidx t, .Regidx s, .Regidx d, .OR)) => ⟨.or d s t, rfl⟩
  | .explicit (.JALR (i, .Regidx s, .Regidx d)) => ⟨.jalr d s i, rfl⟩
  | .explicit (.LOAD (i, .Regidx s, .Regidx d, false, 8)) => ⟨.ld d s i, rfl⟩
  | .explicit (.STORE (i, .Regidx t, .Regidx s, 8)) => ⟨.sd s t i, rfl⟩
  | .explicit (.FENCE (fm, pred, succ, .Regidx s, .Regidx d)) =>
      ⟨.fence fm pred succ s d, rfl⟩
  | op => ⟨.simple op, rfl⟩

def covered (va : Addr) : Prop :=
  (0xffffffff80200000 ≤ va.toNat ∧ va.toNat < 0xffffffff80400000) ∨
  (0xffff800000000000 ≤ va.toNat ∧ va.toNat < 0xffff808000000000)

instance (va : Addr) : Decidable (covered va) := by unfold covered; infer_instance

def dataPA (va : Addr) : Addr :=
  if 0xffffffff80200000 ≤ va.toNat then phys va else physLinear va

def accessOK (va : Addr) (bank : RamBank) : Prop :=
  covered va ∧ va.toNat % 8 = 0 ∧ bank.contains (dataPA va) 8 ∧ (dataPA va).toNat % 8 = 0

instance (va : Addr) (bank : RamBank) : Decidable (accessOK va bank) := by unfold accessOK; infer_instance

/-- Force a numerically known operand before comparing addresses. With a
symbolic register tail the evaluator can otherwise leave arithmetic
suspended even after the relevant register update selects a constant.
The equation below discharges this wrapper in all reasoning rules. -/
def withWord {α : Type} (x : Addr) (f : Addr → α) : α :=
  Nat.casesOn x.toNat (f 0) fun k => f (BitVec.ofNat 64 (Nat.succ k))

theorem withWord_eq {α : Type} (x : Addr) (f : Addr → α) :
    withWord x f = f x := by
  have hx : BitVec.ofNat 64 x.toNat = x := by simp
  unfold withWord
  generalize x.toNat = m at hx ⊢
  cases m <;> exact congrArg f hx

def applyWord (f : Addr → Addr → Addr) (x y : Addr) : Addr :=
  withWord x fun u => withWord y fun v => f u v

theorem applyWord_eq (f : Addr → Addr → Addr) (x y : Addr) : applyWord f x y = f x y := by
  rw [applyWord, withWord_eq, withWord_eq]

def checkedWrite (r : RegMap) (xs : Slots) (npc : Addr) (d : Reg) (v : Addr) :
    Option (Addr × State) :=
  if d ≠ 0 then some (npc, ⟨r.set d v, xs⟩) else none

def computeSimple (pc npc : Addr) (r : RegMap) (xs : Slots) : Bare.Op → Option (Addr × State)
  | .explicit _ | .sd .. => none
  | .branch b s t i =>
    if s ≠ 0 ∧ (pc + BitVec.signExtend 64 i).toNat % 2 = 0 then
      withWord (r.get s) fun x => withWord (r.get t) fun y =>
        some ((if bcond b x y then pc + BitVec.signExtend 64 i else npc), ⟨r, xs⟩)
    else none
  | .auipc d i =>
    if d ≠ 0 then some (npc, ⟨(MachCSL.Binary.Op.auipc d i).next pc r, xs⟩) else none
  | .lui d i =>
    if d ≠ 0 then some (npc, ⟨(MachCSL.Binary.Op.lui d i).next pc r, xs⟩) else none
  | .addi d s i =>
    if d ≠ 0 then some (npc, ⟨r.set d (applyWord (· + ·) (r.get s) (BitVec.signExtend 64 i)), xs⟩) else none
  | .ori d s i =>
    if d ≠ 0 then some (npc, ⟨r.set d (applyWord (· ||| ·) (r.get s) (BitVec.signExtend 64 i)), xs⟩) else none
  | .slli d s i =>
    if d ≠ 0 then some (npc, ⟨r.set d (withWord (r.get s) fun x => x <<< i.toNat), xs⟩) else none
  | .srli d s i =>
    if d ≠ 0 then some (npc, ⟨r.set d (withWord (r.get s) fun x => x >>> i.toNat), xs⟩) else none
  | .add d s t =>
    if d ≠ 0 then some (npc, ⟨r.set d (applyWord (· + ·) (r.get s) (r.get t)), xs⟩) else none
  | .sub d s t =>
    if d ≠ 0 then some (npc, ⟨r.set d (applyWord (· - ·) (r.get s) (r.get t)), xs⟩) else none
  | .and d s t =>
    if d ≠ 0 then some (npc, ⟨r.set d (applyWord (· &&& ·) (r.get s) (r.get t)), xs⟩) else none

def Action.compute (pc npc : Addr) (r : RegMap) (xs : Slots) (a : Action)
    (bank : RamBank := bootMachine.ram) : Option (Addr × State) := match a with
  | .simple op => computeSimple pc npc r xs op
  | .andi d s i => checkedWrite r xs npc d (applyWord (· &&& ·) (r.get s) (BitVec.signExtend 64 i))
  | .xor d s t => checkedWrite r xs npc d (applyWord (· ^^^ ·) (r.get s) (r.get t))
  | .or d s t => checkedWrite r xs npc d (applyWord (· ||| ·) (r.get s) (r.get t))
  | .jalr d s i =>
    let target := withWord (r.get s) (fun x => jumpPc (x + BitVec.signExtend 64 i))
    if d = 0 then some (target, ⟨r, xs⟩) else some (target, ⟨r.set d npc, xs⟩)
  | .ld d s i =>
    withWord (r.get s) fun x =>
    let va := x + BitVec.signExtend 64 i
    if d ≠ 0 ∧ accessOK va bank then
      (Block.lookup (dataPA va) xs).map fun v => (npc, ⟨r.set d v, xs⟩)
    else none
  | .sd s t i =>
    withWord (r.get s) fun x =>
    let va := x + BitVec.signExtend 64 i
    if accessOK va bank then
      (Block.lookup (dataPA va) xs).map fun _ =>
        (npc, ⟨r, Block.replace (dataPA va) (r.get t) xs⟩)
    else none
  | .fence fm pred succ _ _ =>
    if fm = 0 ∧ ((pred = 2 ∧ succ = 3) ∨ (pred = 3 ∧ succ = 1)) then
      some (npc, ⟨r, xs⟩)
    else none

/-- Use a concrete checked bank so block reduction does not need the
target board. Soundness requires that the board covers that bank. -/
def run (pc : Addr) (s : State) (code : Switch.Code) (bank : RamBank := kernelWindow) :
    Option (Addr × State) := match code with
  | [] => some (pc, s)
  | (p, i) :: rest =>
    withWord pc fun x =>
    if x = p ∧ CodeRange p 4 then
      ((recover i.op).val.compute p (i.npc p) s.regs s.slots bank).bind fun q =>
        run q.1 q.2 rest bank
    else none

end M0.Mapped
