import M0.Certificates.Checks.Logic

/-! The scalar part of a check over parameterized device-tree slices.
Every successful instruction denotes the same instruction in Reloc. -/
namespace M0.Runtime.Reloc.Pattern
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Rust.PostFdt

set_option maxHeartbeats 3800000
set_option maxRecDepth 32768


def Arg.literal (v : PAddr) : Arg := .lit (Word.val v)
def Bank := Reg → Arg

namespace Bank
def get (r : Bank) (d : Reg) := if d = 0#5 then Arg.literal 0 else r d
def set (r : Bank) (d : Reg) (v : Arg) : Bank := fun j => if j = d then v else r j
def eval (p : Params) (r : Bank) : Regs := fun d => (r d).eval p

def force {α : Type} (a : Arg) (f : Arg → α) : α :=
  match a with
  | .lit x => withWord x.low (fun v => f (.lit ⟨x.axis,v⟩))
  | .ptr x => withWord x.low (fun v => f (.ptr ⟨x.axis,v⟩))
  | .reg d => f (.reg d)

theorem force_eq {α : Type} (a : Arg) (f : Arg → α) : force a f = f a := by
  cases a <;> simp [force,withWord_eq]

def write (npc : PAddr) (r : Bank) (d : Reg) (v : Option Arg) : Option (PAddr × Bank) :=
  if d ≠ 0 then v.bind fun x => force x fun y => some (npc,r.set d y) else none

def simple (pc npc : PAddr) (r : Bank) : Bare.Op → Option (PAddr × Bank)
  | .branch op s t i =>
    if s ≠ 0 ∧ (pc + BitVec.signExtend 64 i).toNat % 2 = 0 then
      (Arg.test op (r.get s) (r.get t)).map fun taken =>
        (if taken then pc + BitVec.signExtend 64 i else npc,r)
    else none
  | .auipc d i => write npc r d (some (.literal (pc + BitVec.signExtend 64 (i ++ 0#12))))
  | .lui d i => write npc r d (some (.literal (BitVec.signExtend 64 (i ++ 0#12))))
  | .addi d s i => write npc r d ((r.get s).add (.literal (i.signExtend 64)))
  | .ori d s i => write npc r d (Arg.unary (· ||| i.signExtend 64) (r.get s))
  | .slli d s i => write npc r d (Arg.unary (· <<< i.toNat) (r.get s))
  | .srli d s i => write npc r d (Arg.unary (· >>> i.toNat) (r.get s))
  | .add d s t => write npc r d ((r.get s).add (r.get t))
  | .sub d s t => write npc r d ((r.get s).sub (r.get t))
  | .and d s t => write npc r d ((r.get s).band (r.get t))
  | _ => none

def core (pc npc : PAddr) (r : Bank) : Action → Option (PAddr × Bank)
  | .simple op => simple pc npc r op
  | .andi d s i => write npc r d ((r.get s).band (.literal (i.signExtend 64)))
  | .xor d s t => write npc r d (Arg.binary (· ^^^ ·) (r.get s) (r.get t))
  | .or d s t => write npc r d (Arg.binary (· ||| ·) (r.get s) (r.get t))
  | .fence fm pred succ _ _ =>
    if fm = 0 ∧ ((pred = 2 ∧ succ = 3) ∨ (pred = 3 ∧ succ = 1)) then some (npc,r) else none
  | .jalr d s i =>
    ((r.get s).fixed.bind Value.literal).map fun x =>
      (jumpPc (x + BitVec.signExtend 64 i),if d = 0 then r else r.set d (.literal npc))
  | _ => none

def integer (r : Bank) : IntegerOp → Option Arg
  | .sltu s t => Arg.sltu (r.get s) (r.get t)
  | .sltiu s k => Arg.sltu (r.get s) (.literal (k.signExtend 64))
  | .xori s k => Arg.unary (· ^^^ k.signExtend 64) (r.get s)
  | .addiw s k => Arg.unary (fun x =>
      BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (x + k.signExtend 64))) (r.get s)
  | .slliw s k => Arg.unary (fun x =>
      BitVec.signExtend 64 (BitVec.extractLsb' 0 32 x <<< k.toNat)) (r.get s)
  | .srliw s k => Arg.unary (fun x =>
      BitVec.signExtend 64 (BitVec.extractLsb' 0 32 x >>> k.toNat)) (r.get s)
  | .srai s k => Arg.unary (fun x => LeanRV64D.Functions.shift_bits_right_arith x k) (r.get s)
  | .mul s t => Arg.binary (· * ·) (r.get s) (r.get t)
  | _ => none


variable (p : Params) {r t : Bank} {pc npc pf : PAddr}

@[simp] theorem literal (k : PAddr) : (Arg.literal k).eval p = .lit k := by
  simp [Arg.literal,Arg.eval]

@[simp] theorem get_eval (r : Bank) (d : Reg) : (r.eval p).get d = (r.get d).eval p := by
  simp only [Regs.get,get]
  split <;> simp [eval]

@[simp] theorem set_eval (r : Bank) (d : Reg) (v : Arg) :
    (r.set d v).eval p = (r.eval p).set d (v.eval p) := by
  funext j
  simp only [set,eval,Regs.set]
  split <;> rfl

theorem write_ok {d : Reg} {v : Option Arg} {w : Option Value}
    (h : write npc r d v = some (pf,t)) (ok : ∀ z, v = some z → w = some (z.eval p)) :
    Regs.write npc (r.eval p) d w = some (pf,t.eval p) := by
  unfold write at h
  split at h <;> try contradiction
  rename_i yes
  obtain ⟨z,hz,eq⟩ := Option.bind_eq_some_iff.mp h
  rw [force_eq] at eq
  cases eq
  rw [Regs.write,ite_eq_left yes,ok _ hz,Option.bind_some,Value.force_eq,set_eval]

theorem simple_ok {op : Bare.Op} (h : simple pc npc r op = some (pf,t)) :
    Regs.simple pc npc (r.eval p) op = some (pf,t.eval p) := by
  cases op <;> simp only [simple,reduceCtorEq] at h <;> try contradiction
  case branch =>
    split at h <;> try contradiction
    rename_i ok
    obtain ⟨_,test,eq⟩ := Option.map_eq_some_iff.mp h
    cases eq
    rw [Regs.simple,ite_eq_left ok,get_eval,get_eval,Arg.test_ok p test,Option.map_some]
  all_goals
    simp only [Regs.simple,get_eval]
    apply write_ok p h
    intro z hz
    first
      | cases hz; rw [literal]
      | simpa only [literal] using Arg.add_ok p hz
      | exact Arg.sub_ok p hz
      | exact Arg.band_ok p hz
      | exact Arg.unary_ok p _ hz

theorem core_ok {op : Action} (h : core pc npc r op = some (pf,t)) :
    Regs.core pc npc (r.eval p) op = some (pf,t.eval p) := by
  cases op <;> simp only [core,reduceCtorEq] at h <;> try contradiction
  case simple => exact simple_ok p h
  case fence =>
    split at h <;> try contradiction
    rename_i ok
    cases h
    rw [Regs.core,ite_eq_left ok]
  case jalr =>
    obtain ⟨x,hx,eq⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨_,v,hx⟩ := Option.bind_eq_some_iff.mp hx
    cases eq
    rw [Regs.core,get_eval,Arg.fixed_ok p v,hx,Option.map_some]
    split <;> simp only [set_eval,literal]
  all_goals
    simp only [Regs.core,get_eval]
    apply write_ok p h
    intro z hz
    first | simpa only [literal] using Arg.band_ok p hz | exact Arg.binary_ok p _ hz

theorem integer_ok {op : IntegerOp} {v : Arg} (h : integer r op = some v) :
    Regs.integer (r.eval p) op = some (v.eval p) := by
  cases op <;> simp only [integer,reduceCtorEq] at h <;> try contradiction
  all_goals
    simp only [Regs.integer,get_eval]
    first | simpa only [literal] using Arg.sltu_ok p h | exact Arg.binary_ok p _ h | exact Arg.unary_ok p _ h

end Bank
end M0.Runtime.Reloc.Pattern
