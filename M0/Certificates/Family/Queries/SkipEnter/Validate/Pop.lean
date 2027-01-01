import M0.Certificates.Family.Queries.SkipEnter.Validate.Fill

/-! Restore the spill area and return to the caller. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipEnter.Validate
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr Writable storeStep)
open SkipReturn (Slot)

set_option maxHeartbeats 6000000
set_option maxRecDepth 65536

variable [Stack.Window] {mask : Mask} {d : Data} {s t : Model} {r : Regs} {cs : Cells}
  {sp cur p n a dst high ra : PAddr} {caller v : Value} {j len size i : Nat}

open private M0.Runtime.Reloc.Family.Queries.Nop.addStep from M0.Certificates.Family.Queries.Nop

private def copied (r orig : Regs) :=
  let y := r.set 8 (orig.get 8)
  let y := y.set 9 (orig.get 9)
  let y := y.set 18 (orig.get 18)
  let y := y.set 19 (orig.get 19)
  let y := y.set 20 (orig.get 20)
  let y := y.set 21 (orig.get 21)
  let y := y.set 22 (orig.get 22)
  let y := y.set 23 (orig.get 23)
  let y := y.set 24 (orig.get 24)
  let y := y.set 25 (orig.get 25)
  let y := y.set 26 (orig.get 26)
  let y := y.set 27 (orig.get 27)
  y

private def ending := rv_sites% KA.snapshot [rv_pc% KA.fromUtf8 [168],rv_pc% KA.fromUtf8 [170]]

private theorem jump (h : r.get 1 = .lit ra) (stack : r.get 2 = .lit (base sp)) :
    Family.sites mask d (rv_pc% KA.fromUtf8 [168]) ⟨r,cs⟩ ending =
      some (jumpPc ra,Model.mk (r.set 2 (.lit sp)) cs) := by
  have plus : (r.get 2).add (.lit ((96#12).signExtend 64)) = some (.lit sp) := by
    rw [stack]
    change some (Value.lit (sp+(-96)+96)) = _
    rw [BitVec.add_assoc,show (-96:PAddr)+96 = 0 by decide,show sp+(0:PAddr) = sp from BitVec.add_zero sp]
  have ret : (r.set 2 (.lit sp)).get 1 = .lit ra := h
  unfold ending
  rw [M0.Runtime.Reloc.Family.Queries.Nop.addStep 2 96 (.lit sp) plus,
    Family.sites,ite_eq_left ⟨by kernel_rfl,by kernel_rfl⟩]
  change (act d (rv_pc% KA.fromUtf8 [169]) (rv_pc% KA.fromUtf8 [170]) ⟨r.set 2 (.lit sp),cs⟩
    (.core (.jalr 0 1 0))).bind _ = _
  simp only [act,Regs.core,ret]
  change some (jumpPc (ra+0),Model.mk (r.set 2 (.lit sp)) cs) = _
  rw [show ra+(0:PAddr) = ra from BitVec.add_zero _]

private theorem restore {orig : Regs} (h : Live r sp dst ra j size) (st : Stored cs sp orig) :
    Family.sites mask d restoring ⟨r.set 13 (.lit 0),cs⟩ restoreCode =
      some (jumpPc ra,Model.mk ((copied (r.set 13 (.lit 0)) orig).set 2 (.lit sp)) cs) := by
  unfold restoreCode
  rw [load (a := base sp) 8 2 88 (orig.get 8) (by exact h.stack) (by exact (st.slot 11).load)]
  rw [load (a := base sp) 9 2 80 (orig.get 9) (by exact h.stack) (by exact (st.slot 10).load)]
  rw [load (a := base sp) 18 2 72 (orig.get 18) (by exact h.stack) (by exact (st.slot 9).load)]
  rw [load (a := base sp) 19 2 64 (orig.get 19) (by exact h.stack) (by exact (st.slot 8).load)]
  rw [load (a := base sp) 20 2 56 (orig.get 20) (by exact h.stack) (by exact (st.slot 7).load)]
  rw [load (a := base sp) 21 2 48 (orig.get 21) (by exact h.stack) (by exact (st.slot 6).load)]
  rw [load (a := base sp) 22 2 40 (orig.get 22) (by exact h.stack) (by exact (st.slot 5).load)]
  rw [load (a := base sp) 23 2 32 (orig.get 23) (by exact h.stack) (by exact (st.slot 4).load)]
  rw [load (a := base sp) 24 2 24 (orig.get 24) (by exact h.stack) (by exact (st.slot 3).load)]
  rw [load (a := base sp) 25 2 16 (orig.get 25) (by exact h.stack) (by exact (st.slot 2).load)]
  rw [load (a := base sp) 26 2 8 (orig.get 26) (by exact h.stack) (by exact (st.slot 1).load)]
  rw [load (a := base sp) 27 2 0 (orig.get 27) (by exact h.stack) (by exact (st.slot 0).load)]
  change Family.sites mask d (rv_pc% KA.fromUtf8 [168]) ⟨copied (r.set 13 (.lit 0)) orig,cs⟩ ending = _
  exact jump (r := copied (r.set 13 (.lit 0)) orig) h.ra h.stack

theorem pop (area : Buffer d sp dst high) (keep : Live r sp dst ra j size) :
    ∃ t, Family.run mask d Ascii.resultPC ⟨r,spill s.cells sp s.regs⟩ 2 = some (jumpPc ra,t) ∧
      Success s t sp dst high j size := by
  have restored := restore (mask := mask) (d := d) keep
    (stored (cs := s.cells) (r := s.regs) (j := j) (size := size) area)
  have set := result (cs := spill s.cells sp s.regs) (j := j) (size := size) area
  rw [Family.run,fill keep area,Option.bind_some,Family.run,mark keep area,restored,
    Option.bind_some,Family.run]
  exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    set.1,set.2.1,set.2.2,fun _ _ lo hi => untouched area lo (.inl hi),Validate.keep area⟩

end M0.Runtime.Reloc.Family.Queries.SkipEnter.Validate
