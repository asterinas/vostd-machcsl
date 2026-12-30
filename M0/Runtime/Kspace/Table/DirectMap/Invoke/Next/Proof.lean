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

def advanced (s : State) (pa target remaining : PAddr) (l : Page) :=
  ((s.set 20 (target + l.word)).set 25 (pa + l.word)).set 19 (remaining-l.word)

def placed (s : State) (d : Nat) (pa target remaining : PAddr) (l : Page) : State :=
  ⟨(advanced s pa target remaining l).regs,record s.mem d pa l⟩

def result (s : State) (d : Nat) (pa target remaining : PAddr) (l : Page) :=
  let t := ((placed s d pa target remaining l).set 10 (Stack.addr d + 48)).set 11 (Stack.addr d + 208)
  (t.set 1 (PcRel.upper callPC KA.cursorMap)).set 1 returnPC

theorem advanceRun (h : Ready s d pa target remaining l) :
    Early.run advancePC s advance imageBank = some (putPC,advanced s pa target remaining l) := by
  have dest : s.regs.get 20 + s.regs.get 12 = target + l.word := by rw [h.target,h.width]
  have step : s.regs.get 12 + s.regs.get 10 = pa + l.word := by
    rw [h.width,h.address,BitVec.add_comm]
  have rest : s.regs.get 19 - s.regs.get 12 = remaining - l.word := by rw [h.size,h.width]
  apply Instruction.link (ops := rv_ops% advance) (by kernel_rfl)
  erw [Segment.add (target + l.word) (by exact dest),Segment.add (pa + l.word) (by exact step),
    Steps.sub (remaining - l.word) (by exact rest)]
  rfl

theorem putRun (h : Ready s d pa target remaining l) :
    Early.run putPC (advanced s pa target remaining l) putArgs imageBank =
      some (passPC,placed s d pa target remaining l) := by
  have a := full h.room h.space
  have b := single h.room h.space 208
  have c := single h.room h.space 209
  have f := double h.room h.space
  have g := single h.room h.space 212
  have wa := Writes.store s.mem (atPA d 216) 8 pa
  have wb := Writes.store (address s.mem d pa) (atPA d 208) 1 1
  have wc := Writes.store (present s.mem d pa) (atPA d 209) 1 l.level
  have wf := Writes.store (tagged s.mem d pa l) (atPA d 210) 2 0x304
  have one : Store.sb.value (s.regs.get 24) = 1 := by rw [h.present]; rfl
  have tag : Store.sb.value (s.regs.get 11) = l.level := by
    rw [h.level]
    cases l with
    | base => rfl
    | large k => cases k <;> rfl
  have attr : Store.sh.value (s.regs.get 22) = 0x304 := by rw [h.flags]; rfl
  have kind : Store.sb.value (s.regs.get 23) = 2 := by rw [h.kind]; rfl
  apply Instruction.link (ops := rv_ops% putArgs) (by kernel_rfl)
  erw [Segment.store (op := .sd) (va := Stack.addr d + 216) a.ok a.space pa
      (by exact congrArg (· + 216) h.stack) (by exact h.address),
    Segment.store (op := .sb) (va := Stack.addr d + 208) b.ok (wa.has b.space) 1
      (by exact congrArg (· + 208) h.stack) (by exact one),
    Segment.store (op := .sb) (va := Stack.addr d + 209) c.ok (wb.has (wa.has c.space)) l.level
      (by exact congrArg (· + 209) h.stack) (by exact tag),
    Segment.store (op := .sh) (va := Stack.addr d + 210) f.ok (wc.has (wb.has (wa.has f.space))) 0x304
      (by exact congrArg (· + 210) h.stack) (by exact attr),
    Segment.store (op := .sb) (va := Stack.addr d + 212) g.ok (wf.has (wc.has (wb.has (wa.has g.space)))) 2
      (by exact congrArg (· + 212) h.stack) (by exact kind)]
  rfl

theorem passRun (h : Ready s d pa target remaining l) :
    Early.run passPC (placed s d pa target remaining l) pass imageBank = some (exitPC,result s d pa target remaining l) := by
  apply Instruction.link (ops := rv_ops% pass) (by kernel_rfl)
  erw [Steps.addi (Stack.addr d + 48) (by exact congrArg (· + 48) h.stack),
    Steps.addi (Stack.addr d + 208) (by exact congrArg (· + 208) h.stack),
    PadIntegral.core 1 (PcRel.upper callPC KA.cursorMap)]
  kernel_rfl

theorem execute (h : Ready s d pa target remaining l) :
    Early.run advancePC s invoke imageBank = some (exitPC,result s d pa target remaining l) :=
  Early.run_chain (Early.run_chain (advanceRun h) (putRun h)) (passRun h)

theorem post (h : Ready s d pa target remaining l) : Post s (result s d pa target remaining l) d pa target remaining l := by
  have out := fields h.room h.space pa l
  refine ⟨h.stack,rfl,rfl,h.width,rfl,rfl,rfl,rfl,?_,out.present,out.level,out.flags,out.kind,
    out.address,fun ok => out.writes.has (h.space ok),out.edits,out.writes⟩
  intro k other
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at other
  obtain ⟨a,b,c,e,f,g⟩ := other
  simp only [result,placed,advanced,State.set,RegMap.get,RegMap.set,ite_eq_right a,ite_eq_right b,
    ite_eq_right c,ite_eq_right e,ite_eq_right f,ite_eq_right g]

end M0.Runtime.Kspace.Table.DirectMap.Invoke.Next
