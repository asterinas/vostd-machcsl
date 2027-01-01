import M0.Certificates.Family.Queries.SkipEnter.Properties.Spec
import M0.Certificates.Family.Queries.SkipEnter.Validate.Op
import M0.Certificates.Family.Queries.SkipReturn.Properties

/-! The first FDT_PROP initializes s3. Later iterations re-enter at [90].
After the parser returns, the caller checks for at least one more token. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipEnter.Properties
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (Source Word BytesAt Writable addr add4 cancel4 storeStep)

set_option maxHeartbeats 4400000
set_option maxRecDepth 65536

variable [Stack.Window] {mask : Mask} {d : Data} {dt : File}
  {s : Model} {r : Regs} {cs : Cells} {sp cur p n : PAddr} {caller : Value} {j len k limit stop : Nat}

theorem first (src : Source d dt) (h : Parent s sp cur caller)
    (pos : Position s.cells cur j len) (tag : Word dt mask j 3) :
    ∃ t, Family.run mask d SkipReturn.property s 2 = some (call,t) ∧
      Live t sp cur caller ∧ High s.regs t.regs ∧ t.cells = s.cells := by
  obtain ⟨u,step,ready,prop,_,same⟩ := SkipReturn.propertyWord src h pos.ptr.load tag (by decide)
  let t : Model := ⟨u.regs.set 19 (.lit 3),u.cells⟩
  have init : Family.step mask d SkipReturn.firstProperty u = some (call,t) := by unfold t; kernel_rfl
  refine ⟨t,?_,⟨⟨ready.stack,ready.cursor,ready.arg⟩,prop,rfl⟩,
    (High.step step (by kernel_rfl)).trans (High.step init (by kernel_rfl)),same⟩
  rw [Family.run,step,ite_eq_left rfl,Option.bind_some,Family.run,init,Option.bind_some,Family.run]

private def callCode := rv_sites% KA.snapshot [call,resume]

theorem invoke (h : Live s sp cur caller) :
    ∃ t, Family.step mask d call s = some (KA.nodeProperty,t) ∧
      Input t sp cur caller ∧ t.cells = s.cells := by
  cases s with
  | mk r cs =>
    let u := r.set 10 (.lit (sp+8))
    let v := u.set 11 (.lit cur)
    let t := ((v.set 12 caller).set 1 (.lit ((rv_pc% KA.skipNode [93])+(-4096)))).set 1 (.lit resume)
    refine ⟨⟨t,cs⟩,?_,⟨⟨⟨h.stack,h.cursor,h.arg⟩,h.prop,h.bound⟩,rfl,rfl,rfl,rfl⟩,rfl⟩
    have stack : r.get 2 = .lit sp := h.stack
    change Family.sites mask d call ⟨r,cs⟩ callCode = _
    unfold callCode
    rw [Validate.writeReg 10 (.simple (.addi 10 2 8)) (.lit (sp+8))
      (by intros; rw [Regs.core,Regs.simple,stack];rfl),
      move (r := u) 11 8 (.lit cur) h.cursor,move (r := v) 12 9 caller h.arg]
    rfl

private def guardCode := rv_sites% KA.snapshot [resume,check]

theorem guard (h : Live s sp cur caller) (pos : Position s.cells cur j len)
    (room : 4 ≤ len) (small : len < 2^64) :
    ∃ t, Family.step mask d resume s = some (check,t) ∧
      Live t sp cur caller ∧ t.regs.get 10 = .lit (addr len) ∧ t.cells = s.cells := by
  cases s with
  | mk r cs =>
    let t := r.set 10 (.lit (addr len))
    have test : bcond .BGEU (addr 3) (addr len) = !decide (3 < len) :=
      congrArg (!·) (Ascii.ult (by decide) small)
    refine ⟨⟨t,cs⟩,?_,⟨⟨h.stack,h.cursor,h.arg⟩,h.prop,h.bound⟩,rfl,rfl⟩
    change Family.sites mask d resume ⟨r,cs⟩ guardCode = _
    unfold guardCode
    rw [load 10 8 8 (.lit (addr len)) h.cursor pos.left.load,
      Validate.branch (r := t) .BGEU 19 10 0x17c (addr 3) (addr len)
        (rv_pc% KA.skipNode [222]) check h.bound rfl,test,decide_eq_true (by omega : 3 < len)]
    rfl

end M0.Runtime.Reloc.Family.Queries.SkipEnter.Properties
