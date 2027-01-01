import M0.Certificates.Family.Queries.SkipEnter.Steps

/-! The first child initializes s3. A sibling enters immediately after
that instruction. In both cases the return address names the same guard. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipEnter
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (Source Word BytesAt Writable addr add4 cancel4 storeStep)

set_option maxHeartbeats 4400000
set_option maxRecDepth 65536

variable [Stack.Window] {mask : Mask} {d : Data} {dt : File}
  {s : Model} {r : Regs} {cs : Cells} {sp cur p n : PAddr} {caller : Value} {j len : Nat}

private def callCode := rv_sites% KA.snapshot [again,resume]

theorem recur (h : Ready s sp cur caller) :
    ∃ t, Family.step mask d again s = some (KA.skipNode,t) ∧ Call s t sp cur caller := by
  cases s with
  | mk r cs =>
    let t := (((r.set 10 (.lit cur)).set 11 caller).set 1 (.lit (rv_pc% KA.skipNode [125]))).set 1 (.lit resume)
    refine ⟨⟨t,cs⟩,?_,⟨⟨h.stack,rfl,rfl⟩,⟨⟨h.stack,h.cursor,h.arg⟩,h.child,h.bound⟩,rfl,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩⟩
    change Family.sites mask d again ⟨r,cs⟩ callCode = _
    unfold callCode
    rw [move 10 8 (.lit cur) h.cursor,move (r := r.set 10 (.lit cur)) 11 9 caller h.arg]
    rfl

theorem descend (h : Parent s sp cur caller) (test : s.regs.get 18 = .lit 0x01000000) :
    ∃ t, Family.run mask d first s 2 = some (KA.skipNode,t) ∧ Call s t sp cur caller := by
  let u := Model.mk (s.regs.set 19 (.lit 3)) s.cells
  have initial : Family.step mask d first s = some (again,u) := by unfold u; kernel_rfl
  have ready : Ready u sp cur caller := ⟨⟨h.stack,h.cursor,h.arg⟩,test,rfl⟩
  obtain ⟨t,step,done⟩ := recur (mask := mask) (d := d) ready
  refine ⟨t,?_,⟨done.toEntry,done.saved,done.ret,done.cells,
    (High.step initial (by kernel_rfl)).trans done.high⟩⟩
  rw [Family.run,initial,Option.bind_some,Family.run,step,Option.bind_some,Family.run]

end M0.Runtime.Reloc.Family.Queries.SkipEnter
