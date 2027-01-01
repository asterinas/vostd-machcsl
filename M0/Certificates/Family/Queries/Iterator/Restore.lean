import M0.Certificates.Family.Queries.Iterator.Spec

/-! The iterator names the child before calling skip_current_node. The
output words and five suspended registers survive any recursive depth. -/
namespace M0.Runtime.Reloc.Family.Queries.Iterator
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipReturn (Slot Protects)

set_option maxHeartbeats 4600000
set_option maxRecDepth 65536

variable {mask : Mask} {d : Data} {dt : File} {f : Child.Frame}
  {q t : Model} {cs xs ys : Cells} {a : PAddr} {n : Nat} {v : Value}

theorem word.slot (h : word cs a v) : Slot cs a v := ⟨h.1,h.2.1,h.2.2⟩

theorem kept.after (h : kept f xs a v) (safe : Protects xs ys (sp f) (cursor f)) :
    Slot ys a v := safe _ _ h.1 h.2.1 h.2.2.slot

theorem field.after (h : field f xs n v) (safe : Protects xs ys (sp f) (cursor f)) :
    lookup n 8 ys = some v := by
  have seen := (h.2.after safe).known
  rwa [h.1] at seen

private def code := rv_sites% KA.initSnapshot [restore,rv_pc% KA.fdtChild [81]]
open private M0.Runtime.Reloc.Family.Queries.Nop.addStep from M0.Certificates.Family.Queries.Nop

theorem pop (stack : q.regs.get 2 = .lit (base f)) (saved : slots f cs)
    (safe : Protects cs q.cells (sp f) (cursor f)) :
    ∃ t, Family.run mask d (jumpPc back) q 2 = some (jumpPc f.ret,t) ∧
      t.regs.get 1 = .lit f.ret ∧ t.regs.get 2 = .lit (base f+64) ∧
      t.regs.get 8 = .reg 8 ∧ t.regs.get 9 = .reg 9 ∧
      t.regs.get 18 = .reg 18 ∧ t.regs.get 19 = .reg 19 ∧
      High q.regs t.regs ∧ t.cells = q.cells := by
  obtain ⟨ra,s0,s1,s2,s3⟩ := saved
  cases q with
  | mk r xs =>
    let a := r.set 1 (.lit f.ret)
    let b := a.set 8 (.reg 8)
    let c := b.set 9 (.reg 9)
    let e := c.set 18 (.reg 18)
    let g := e.set 19 (.reg 19)
    have h : r.get 2 = .lit (base f) := stack
    have add : (g.get 2).add (.lit 64) = some (.lit (base f+64)) := by
      change (r.get 2).add _ = _
      rw [h]; rfl
    refine ⟨⟨g.set 2 (.lit (base f+64)),xs⟩,?_,rfl,rfl,rfl,rfl,rfl,rfl,
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
    have hop : Family.step mask d (jumpPc back) ⟨r,xs⟩ = some (restore,⟨r,xs⟩) := by
      kernel_rfl
    have last : Family.step mask d restore ⟨r,xs⟩ =
        some (jumpPc f.ret,⟨g.set 2 (.lit (base f+64)),xs⟩) := by
      change Family.sites mask d restore ⟨r,xs⟩ code = _
      unfold code
      rw [SkipEnter.load 1 2 56 (.lit f.ret) h (ra.after safe).load,
        SkipEnter.load (r:=a) 8 2 48 (.reg 8) h (s0.after safe).load,
        SkipEnter.load (r:=b) 9 2 40 (.reg 9) h (s1.after safe).load,
        SkipEnter.load (r:=c) 18 2 32 (.reg 18) h (s2.after safe).load,
        SkipEnter.load (r:=e) 19 2 24 (.reg 19) h (s3.after safe).load,
        M0.Runtime.Reloc.Family.Queries.Nop.addStep 2 64 (.lit (base f+64)) add]
      change some (jumpPc (f.ret+0),Model.mk (g.set 2 (.lit (base f+64))) xs) = _
      rw [show f.ret + 0 = f.ret from BitVec.add_zero _]
    rw [Family.run,hop,Option.bind_some,Family.run,last,Option.bind_some]
    rfl

end M0.Runtime.Reloc.Family.Queries.Iterator
