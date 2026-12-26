import M0.Runtime.Reloc.Regs

/-! A successful abstract arithmetic or control instruction has the
same next PC and concrete register file under every admissible base. -/

namespace M0.Runtime.Reloc
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

namespace Regs

def simple (pc npc : PAddr) (r : Regs) : Bare.Op → Option (PAddr × Regs)
  | .branch op s t i =>
    if s ≠ 0 ∧ (pc + BitVec.signExtend 64 i).toNat % 2 = 0 then
      (Value.test op (r.get s) (r.get t)).map fun taken =>
        (if taken then pc + BitVec.signExtend 64 i else npc,r)
    else none
  | .auipc d i => write npc r d (some (.lit (pc + BitVec.signExtend 64 (i ++ 0#12))))
  | .lui d i => write npc r d (some (.lit (BitVec.signExtend 64 (i ++ 0#12))))
  | .addi d s i => write npc r d ((r.get s).add (.lit (i.signExtend 64)))
  | .ori d s i => write npc r d (Value.unary (· ||| i.signExtend 64) (r.get s))
  | .slli d s i => write npc r d (Value.unary (· <<< i.toNat) (r.get s))
  | .srli d s i => write npc r d (Value.unary (· >>> i.toNat) (r.get s))
  | .add d s t => write npc r d ((r.get s).add (r.get t))
  | .sub d s t => write npc r d ((r.get s).sub (r.get t))
  | .and d s t => write npc r d ((r.get s).band (r.get t))
  | _ => none

def core (pc npc : PAddr) (r : Regs) : Action → Option (PAddr × Regs)
  | .simple op => simple pc npc r op
  | .andi d s i => write npc r d ((r.get s).band (.lit (i.signExtend 64)))
  | .xor d s t => write npc r d (Value.binary (· ^^^ ·) (r.get s) (r.get t))
  | .or d s t => write npc r d (Value.binary (· ||| ·) (r.get s) (r.get t))
  | .fence fm pred succ _ _ =>
    if fm = 0 ∧ ((pred = 2 ∧ succ = 3) ∨ (pred = 3 ∧ succ = 1)) then some (npc,r) else none
  | .jalr d s i =>
    (r.get s).literal.map fun x =>
      (jumpPc (x + BitVec.signExtend 64 i),if d = 0 then r else r.set d (.lit npc))
  | _ => none

variable {pc npc pf : PAddr} {r s : Regs}

theorem simple_eq (e : Env) {op : Bare.Op} (h : simple pc npc r op = some (pf,s)) :
    computeSimple pc npc (r.eval e) [] op = some (pf,⟨s.eval e,[]⟩) := by
  cases op <;> simp only [simple,reduceCtorEq] at h <;> try contradiction
  case branch =>
    split at h
    · rename_i ok
      obtain ⟨taken,checked,eq⟩ := Option.map_eq_some_iff.mp h
      cases eq
      simp only [computeSimple,ite_eq_left ok,withWord_eq,eval_get,Value.test_eq e checked]
    contradiction
  all_goals
    simp only [computeSimple,MachCSL.Binary.Op.next,applyWord_eq,withWord_eq,eval_get]
    apply write_eq h
    intro z hz
    first
      | cases hz; rfl
      | exact Value.add_eq e hz
      | exact Value.sub_eq e hz
      | exact Value.band_eq e hz
      | exact Value.unary_eq e _ hz

theorem core_eq (e : Env) (bank : RamBank) {op : Action} (h : core pc npc r op = some (pf,s)) :
    op.compute pc npc (r.eval e) [] bank = some (pf,⟨s.eval e,[]⟩) := by
  cases op <;> simp only [core,reduceCtorEq] at h <;> try contradiction
  case simple => exact simple_eq e h
  case fence =>
    rw [Action.compute]
    split at h
    · rename_i allowed
      cases h
      exact ite_eq_left allowed
    contradiction
  case jalr =>
    obtain ⟨v,found,eq⟩ := Option.map_eq_some_iff.mp h
    cases eq
    simp only [Action.compute,withWord_eq,eval_get,Value.literal_eq e found]
    split
    · rfl
    rw [eval_set]; rfl
  all_goals
    simp only [Action.compute,applyWord_eq,eval_get]
    apply write_eq h
    intro z hz
    first | exact Value.band_eq e hz | exact Value.binary_eq e _ hz

end Regs

end M0.Runtime.Reloc
