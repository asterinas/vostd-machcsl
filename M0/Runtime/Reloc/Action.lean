import M0.Runtime.Reloc.Write
import M0.Runtime.Reloc.Core

/-! Simulation of non-atomic instructions over a relocatable input. -/

namespace M0.Runtime.Reloc
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

structure Model where
  regs : Regs
  cells : Cells

variable [w : Stack.Window]

def Model.state (s : Model) (e : Env) (st : Bytes) (m : Memory) :=
  Stack.frame (s.regs.eval e) st m

def Model.atFrame (s : Model) (e : Env) (st : Bytes) (frame : Bytes → Memory) : State :=
  ⟨s.regs.eval e,frame st⟩

def act (d : Data) (pc npc : PAddr) (s : Model) : Act → Option (PAddr × Model)
  | .core op => (s.regs.core pc npc op).map fun (pf,r) => (pf,⟨r,s.cells⟩)
  | .alu rd op =>
    if rd = 0#5 then none else
      (s.regs.integer op).map fun x => (npc,⟨s.regs.set rd x,s.cells⟩)
  | .load op rd rs k => do
    if rd != 0#5 then
      let a ← (s.regs.get rs).add (.lit (k.signExtend 64))
      let x ← fetch d s.cells op a
      return (npc,⟨s.regs.set rd x,s.cells⟩)
    else none
  | .store op rs rt k => do
    let a ← (s.regs.get rs).add (.lit (k.signExtend 64))
    let cs ← put d s.cells op a (s.regs.get rt)
    return (npc,⟨s.regs,cs⟩)
  | .jump rd k =>
    let pf := pc + BitVec.signExtend 64 k
    if pf.toNat % 2 = 0 then
      some (pf,if rd = 0#5 then s else ⟨s.regs.set rd (.lit npc),s.cells⟩)
    else none

variable {d : Data} {e : Env} {st : Bytes} {frame : Bytes → Memory} {bank : RamBank}
  {pc npc pf : PAddr} {s t : Model}

theorem act_eq (acc : Backing e d bank frame) (mem : Match e st s.cells)
    {op : Act} (h : act d pc npc s op = some (pf,t)) :
    ∃ u, op.run pc npc (s.atFrame e st frame) bank = some (pf,t.atFrame e u frame) ∧
      Match e u t.cells ∧ Allows d st u := by
  cases op <;> rw [act] at h
  case core op =>
    obtain ⟨⟨q,r⟩,run,eq⟩ := Option.map_eq_some_iff.mp h
    cases eq
    refine ⟨st,?_,mem,.refl _ _⟩
    simp only [Act.run,Model.atFrame,Regs.core_eq e bank run,Option.map_some]
  case alu rd op =>
    split at h
    · cases h
    rename_i nzero
    obtain ⟨v,run,eq⟩ := Option.map_eq_some_iff.mp h
    cases eq
    refine ⟨st,?_,mem,.refl _ _⟩
    simp only [Act.run,Model.atFrame,ite_eq_right nzero,State.set,
      Regs.integer_eq e _ _ run,Regs.eval_set]
  case load op rd rs k =>
    split at h
    case isFalse => cases h
    rename_i nz
    obtain ⟨a,addr,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,eq⟩ := Option.bind_eq_some_iff.mp h
    cases eq
    obtain ⟨valid,v,hit,ext⟩ := acc.fetch mem hx
    have he : (s.regs.get rs).eval e + k.signExtend 64 = a.eval e := Value.add_eq e addr
    refine ⟨st,?_,mem,.refl _ _⟩
    simp only [Act.run,Load.run,Model.atFrame,Regs.eval_get,applyWord_eq,withWord_eq,
      he,nz,valid,Bool.and_self,ite_true,hit,ext,Regs.eval_set,Option.map_some]
  case store op rs rt k =>
    obtain ⟨a,addr,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨cs,hx,eq⟩ := Option.bind_eq_some_iff.mp h
    cases eq
    obtain ⟨valid,u,x,hit,out,allowed⟩ := acc.store mem hx
    have he : (s.regs.get rs).eval e + k.signExtend 64 = a.eval e := Value.add_eq e addr
    refine ⟨u,?_,out,allowed⟩
    simp only [Act.run,Store.run,Model.atFrame,Regs.eval_get,applyWord_eq,withWord_eq,
      he,valid,ite_true,hit,Option.map_some]
  case jump rd k =>
    dsimp only at h
    split at h
    case isFalse => cases h
    rename_i ok
    split at h <;> cases h <;> refine ⟨st,?_,mem,.refl _ _⟩
    · rename_i zero
      rw [Act.run,ite_eq_left ok,ite_eq_left zero]
    rename_i nz
    simp only [Act.run,ite_eq_left ok,ite_eq_right nz,Model.atFrame,State.set,
      Regs.eval_set,Value.eval]

end M0.Runtime.Reloc
