import M0.Certificates.Family.Queries.SkipReturn.Proof
import M0.Certificates.Family.Queries.SkipEnter.Call

/-! Reconnect a completed call to the next real recursive call, with the updated stream. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipReturn
open MachCSL M0.Early M0.Bare M0.Mapped SkipTail
set_option maxHeartbeats 4800000
set_option maxRecDepth 65536

variable [Stack.Window] {mask : Mask} {d : Data} {dt : File}
  {s : Model} {r : Regs} {cs : Cells} {p n sp cur : PAddr} {j len k stop limit : Nat}

variable {caller : Value}

private def guardCode := rv_sites% KA.snapshot [resume,afterChild]

/-- The child's return hands its updated cursor to the parent's guard. -/
theorem wake (h : Output s sp cur (parent cur caller) j len)
    (room : 4 ≤ len) (small : len < 2^64) :
    ∃ t, Family.step mask d resume s = some (afterChild,t) ∧
      Returned d t (sp+80) cur j len ∧ SkipEnter.Ready t (sp+80) cur caller ∧
      t.cells = s.cells := by
  have guard : bcond .BGEU 3 (addr len) = false := by
    simp only [bcond,Bool.not_eq_false',BitVec.ult_iff_toNat_lt,addr,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt small]
    exact room
  cases s with
  | mk r cs =>
    let t := r.set 10 (.lit (addr len))
    have bound : t.get 19 = .lit 3 := h.s3
    have cursor : r.get 8 = .lit cur := h.s0
    refine ⟨⟨t,cs⟩,?_,⟨h.stack,h.s0,rfl,h.s2,h.ptr.load⟩,⟨⟨h.stack,h.s0,h.s1⟩,h.s2,h.s3⟩,rfl⟩
    change Family.sites mask d resume ⟨r,cs⟩ guardCode = _
    unfold guardCode
    rw [SkipEnter.load 10 8 8 (.lit (addr len)) cursor h.left.load,Family.sites,
      ite_eq_left ⟨by kernel_rfl,by kernel_rfl⟩]
    change (act d (rv_pc% KA.skipNode [128]) afterChild ⟨t,cs⟩
      (.core (.simple (.branch .BGEU 19 10 304)))).bind _ = _
    simp only [act,Regs.core,Regs.simple,bound]
    change some ((if bcond .BGEU 3 (addr len) then (rv_pc% KA.skipNode [128])+304
      else afterChild),Model.mk t cs) = _
    rw [guard]; rfl

/-- An adjacent BEGIN_NODE takes the actual back-edge, reusing the
caller's existing s3 instead of reinitializing it. -/
theorem again (src : Source d dt) (h : Returned d s sp cur j len)
    (ready : SkipEnter.Ready s sp cur caller) (word : Word dt mask j 1) :
    ∃ t, Family.run mask d afterChild s 2 = some (KA.skipNode,t) ∧
      SkipEnter.Call s t sp cur caller := by
  obtain ⟨u,step,a,b,c,_,_,_,tag,bound,cells⟩ := inspectTag src h word (by decide)
  have ok : SkipEnter.Ready u sp cur caller :=
    ⟨⟨a,b,c.trans ready.arg⟩,tag,bound.trans ready.bound⟩
  obtain ⟨v,call,done⟩ := SkipEnter.recur (mask := mask) (d := d) ok
  refine ⟨v,?_,⟨done.toEntry,done.saved,done.ret,done.cells.trans cells,
      (High.step step (by kernel_rfl)).trans done.high⟩⟩
  rw [Family.run,step,Option.bind_some]
  change Family.run mask d SkipEnter.again u 1 = _
  rw [Family.run,call,Option.bind_some,Family.run]

theorem siblingCall (src : Source d dt) (h : Output s sp cur (parent cur caller) j len)
    (room : 4 ≤ len) (small : len < 2^64) (word : Word dt mask j 1) :
    ∃ t, Family.run mask d resume s 3 = some (KA.skipNode,t) ∧
      SkipEnter.Call s t (sp+80) cur caller := by
  obtain ⟨u,step,post,ready,cells⟩ := wake (mask := mask) (d := d) h room small
  obtain ⟨v,path,done⟩ := again src post ready word
  exact ⟨v,by rw [Family.run,step,Option.bind_some]; exact path,
    ⟨done.toEntry,done.saved,done.ret,done.cells.trans cells,
      (High.step step (by kernel_rfl)).trans done.high⟩⟩

end M0.Runtime.Reloc.Family.Queries.SkipReturn
