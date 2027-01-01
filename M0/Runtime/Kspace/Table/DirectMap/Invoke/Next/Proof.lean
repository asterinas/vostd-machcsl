import M0.Runtime.Kspace.Table.DirectMap.Invoke.Record
import M0.Runtime.Metadata.Borrow.Segment.Arithmetic
import M0.Runtime.Metadata.Borrow.Segment.Steps
import M0.Runtime.Metadata.Steps

/-! Consume the selected mapping size, serialize the argument
and call the cursor map routine without modifying the cursor itself. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Invoke.Next
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Pool.Transfer
open PadIntegral (Read)
open Iris

set_option maxRecDepth 65536
set_option maxHeartbeats 1900000

variable {s t u : State} {d : Nat} {pa target remaining : PAddr} {l : Page}

def advanced (c : Mapper) (s : State) (pa target remaining : PAddr) (l : Page) :=
  ((s.set (Mapper.virt c) (target + l.word)).set (Mapper.ahead c) (pa + l.word)).set (Mapper.len c) (remaining-l.word)

def placed (c : Mapper) (s : State) (d : Nat) (pa target remaining : PAddr) (l : Page) : State :=
  ⟨(advanced c s pa target remaining l).regs,record s.mem d pa l (Mapper.attributes c)⟩

def result (c : Mapper) (s : State) (d : Nat) (pa target remaining : PAddr) (l : Page) :=
  let t := ((placed c s d pa target remaining l).set 10 (Stack.addr d + 48)).set 11 (Stack.addr d + 208)
  (t.set 1 (PcRel.upper (Mapper.callPC c) KA.cursorMap)).set 1 (Mapper.returnPC c)

variable {c : Mapper}

theorem advanceRun (h : ReadyAt c s d pa target remaining l) :
    Early.run (Mapper.advancePC c) s (Mapper.advance c) imageBank = some (Mapper.putPC c,advanced c s pa target remaining l) := by
  have dest : s.regs.get (Mapper.virt c) + s.regs.get 12 = target + l.word := by rw [h.target,h.width]
  have step : s.regs.get 12 + s.regs.get 10 = pa + l.word := by
    rw [h.width,h.address,BitVec.add_comm]
  have rest : s.regs.get (Mapper.len c) - s.regs.get 12 = remaining - l.word := by rw [h.size,h.width]
  cases c
  case' linear => apply Instruction.link (ops := rv_ops% (Mapper.advance .linear)) (by kernel_rfl)
  case' descriptors => apply Instruction.link (ops := rv_ops% (Mapper.advance .descriptors)) (by kernel_rfl)
  case' kernel => apply Instruction.link (ops := rv_ops% (Mapper.advance .kernel)) (by kernel_rfl)
  all_goals
    erw [Segment.add (target + l.word) (by exact dest),Segment.add (pa + l.word) (by exact step),
      Steps.sub (remaining - l.word) (by exact rest)]
    rfl

theorem putRun (h : ReadyAt c s d pa target remaining l) :
    Early.run (Mapper.putPC c) (advanced c s pa target remaining l) (Mapper.putArgs c) imageBank =
      some (Mapper.passPC c,placed c s d pa target remaining l) := by
  have a := full h.room h.space
  have b := single h.room h.space 208
  have slot := single h.room h.space 209
  have f := double h.room h.space
  have g := single h.room h.space 212
  have wa := Writes.store s.mem (atPA d 216) 8 pa
  have wb := Writes.store (address s.mem d pa) (atPA d 208) 1 1
  have wc := Writes.store (present s.mem d pa) (atPA d 209) 1 l.level
  let bits := Mapper.attributes c
  have wf := Writes.store (tagged s.mem d pa l) (atPA d 210) 2 bits
  have one : Store.sb.value (s.regs.get (Mapper.present c)) = 1 := by rw [h.present]; rfl
  have tag : Store.sb.value (s.regs.get 11) = l.level := by
    rw [h.level]
    cases l with
    | base => rfl
    | large k => cases k <;> rfl
  have attr : Store.sh.value (s.regs.get (Mapper.flags c)) = bits := by rw [h.flags]; cases c <;> rfl
  have kind : Store.sb.value (s.regs.get (Mapper.kind c)) = 2 := by rw [h.kind]; rfl
  cases c
  case' linear => apply Instruction.link (ops := rv_ops% (Mapper.putArgs .linear)) (by kernel_rfl)
  case' descriptors => apply Instruction.link (ops := rv_ops% (Mapper.putArgs .descriptors)) (by kernel_rfl)
  case' kernel => apply Instruction.link (ops := rv_ops% (Mapper.putArgs .kernel)) (by kernel_rfl)
  all_goals
    erw [Segment.store (op := .sd) (va := Stack.addr d + 216) a.ok a.space pa
        (by exact congrArg (· + 216) h.stack) (by exact h.address),
      Segment.store (op := .sb) (va := Stack.addr d + 208) b.ok (wa.has b.space) 1
        (by exact congrArg (· + 208) h.stack) (by exact one),
      Segment.store (op := .sb) (va := Stack.addr d + 209) slot.ok (wb.has (wa.has slot.space)) l.level
        (by exact congrArg (· + 209) h.stack) (by exact tag),
      Segment.store (op := .sh) (va := Stack.addr d + 210) f.ok (wc.has (wb.has (wa.has f.space))) bits
        (by exact congrArg (· + 210) h.stack) (by exact attr),
      Segment.store (op := .sb) (va := Stack.addr d + 212) g.ok (wf.has (wc.has (wb.has (wa.has g.space)))) 2
        (by exact congrArg (· + 212) h.stack) (by exact kind)]
    rfl

theorem passRun (h : ReadyAt c s d pa target remaining l) :
    Early.run (Mapper.passPC c) (placed c s d pa target remaining l) (Mapper.pass c) imageBank = some (exitPC,result c s d pa target remaining l) := by
  cases c
  case' linear => apply Instruction.link (ops := rv_ops% (Mapper.pass .linear)) (by kernel_rfl)
  case' descriptors => apply Instruction.link (ops := rv_ops% (Mapper.pass .descriptors)) (by kernel_rfl)
  case' kernel => apply Instruction.link (ops := rv_ops% (Mapper.pass .kernel)) (by kernel_rfl)
  all_goals
    erw [Steps.addi (Stack.addr d + 48) (by exact congrArg (· + 48) h.stack),
      Steps.addi (Stack.addr d + 208) (by exact congrArg (· + 208) h.stack)]
  case linear =>
    erw [PadIntegral.core 1 (PcRel.upper (Mapper.callPC .linear) KA.cursorMap)]
    kernel_rfl
  case descriptors =>
    erw [PadIntegral.core 1 (PcRel.upper (Mapper.callPC .descriptors) KA.cursorMap)]
    kernel_rfl
  case kernel =>
    erw [PadIntegral.core 1 (PcRel.upper (Mapper.callPC .kernel) KA.cursorMap)]
    kernel_rfl

theorem execute (h : ReadyAt c s d pa target remaining l) :
    Early.run (Mapper.advancePC c) s (Mapper.invoke c) imageBank = some (exitPC,result c s d pa target remaining l) :=
  Early.run_chain (Early.run_chain (advanceRun h) (putRun h)) (passRun h)

theorem post (h : ReadyAt c s d pa target remaining l) : PostAt c s (result c s d pa target remaining l) d pa target remaining l := by
  have out := fields h.room h.space pa l (Mapper.attributes c)
  refine ⟨by cases c <;> exact h.stack,rfl,rfl,by cases c <;> exact h.width,
    by cases c <;> rfl,by cases c <;> rfl,by cases c <;> rfl,rfl,?_,out.present,out.level,out.flags,out.kind,
    out.address,fun ok => out.writes.has (h.space ok),out.edits,out.writes⟩
  intro k other
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at other
  obtain ⟨a,b,c,e,f,g⟩ := other
  simp only [result,placed,advanced,State.set,RegMap.get,RegMap.set,ite_eq_right a,ite_eq_right b,
    ite_eq_right c,ite_eq_right e,ite_eq_right f,ite_eq_right g]

end M0.Runtime.Kspace.Table.DirectMap.Invoke.Next
