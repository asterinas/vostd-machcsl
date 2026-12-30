import M0.Certificates.Family.Queries.SkipReturn.Memory
import M0.Certificates.Family.Queries.SkipEnter.Steps

/-! Reload ra, s0–s3, release the 80-byte frame and follow the actual JALR. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipReturn
open MachCSL M0.Early M0.Bare M0.Mapped SkipTail
set_option maxHeartbeats 4800000
set_option maxRecDepth 65536

variable [Stack.Window] {mask : Mask} {d : Data} {dt : File}
  {s : Model} {r : Regs} {cs : Cells} {p n sp cur : PAddr} {j len k stop limit : Nat}

variable {c : Caller}

private def code := rv_sites% KA.snapshot [restore,rv_pc% KA.skipNode [196]]
open private M0.Runtime.Reloc.Family.Queries.Nop.addStep from M0.Certificates.Family.Queries.Nop

theorem pop (stack : s.regs.get 2 = .lit sp) (slots : Saved s.cells sp c) :
    ∃ t, Family.step mask d restore s = some (jumpPc c.ra,t) ∧
      Restored t sp c ∧ t.cells = s.cells := by
  cases s with
  | mk r cs =>
    let a := r.set 1 (.lit c.ra)
    let b := a.set 8 c.s0
    let e := b.set 9 c.s1
    let f := e.set 18 c.s2
    let g := f.set 19 c.s3
    have base : r.get 2 = .lit sp := stack
    have add : (g.get 2).add (.lit 80) = some (.lit (sp+80)) := by
      change (r.get 2).add _ = _
      rw [base]; rfl
    refine ⟨⟨g.set 2 (.lit (sp+80)),cs⟩,?_,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
    change Family.sites mask d restore ⟨r,cs⟩ code = _
    unfold code
    rw [SkipEnter.load 1 2 72 (.lit c.ra) base slots.ra.load,
      SkipEnter.load (r := a) 8 2 64 c.s0 base slots.s0.load,
      SkipEnter.load (r := b) 9 2 56 c.s1 base slots.s1.load,
      SkipEnter.load (r := e) 18 2 48 c.s2 base slots.s2.load,
      SkipEnter.load (r := f) 19 2 40 c.s3 base slots.s3.load,
      M0.Runtime.Reloc.Family.Queries.Nop.addStep 2 80 (.lit (sp+80)) add]
    change some (jumpPc (c.ra+0),Model.mk (g.set 2 (.lit (sp+80))) cs) = _
    rw [show c.ra + 0 = c.ra from BitVec.add_zero _]

end M0.Runtime.Reloc.Family.Queries.SkipReturn
