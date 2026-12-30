import M0.Certificates.Family.Queries.SkipEnter.Validate.Spec

/-! Enter from_utf8 and save all the callee-saved registers before
dispatching on the length of the node name. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipEnter.Validate
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr Writable storeStep)
open SkipReturn (Slot)

set_option maxHeartbeats 6000000
set_option maxRecDepth 65536

variable [Stack.Window] {mask : Mask} {d : Data} {s t : Model} {r : Regs} {cs : Cells}
  {sp cur p n a dst high ra : PAddr} {caller v : Value} {j len size i : Nat}

open private M0.Runtime.Reloc.Family.Queries.Nop.addStep from M0.Certificates.Family.Queries.Nop

private def code := rv_sites% KA.snapshot [KA.fromUtf8,Ascii.enterPC]
private def endCode := rv_sites% KA.snapshot [rv_pc% KA.fromUtf8 [13],Ascii.enterPC]

private theorem code_eq (s : Model) : Family.step mask d KA.fromUtf8 s =
    Family.sites mask d KA.fromUtf8 s code := by kernel_rfl

private theorem guard (h : r.get 12 = .lit (addr size)) (small : size < 2^64) :
    Family.sites mask d (rv_pc% KA.fromUtf8 [13]) ⟨r,cs⟩ endCode =
      some ((if size = 0 then Ascii.resultPC else Ascii.enterPC),Model.mk r cs) := by
  have eq : (addr size == (0 : PAddr)) = decide (size = 0) := by
    by_cases hz : size = 0
    · subst size; rfl
    rw [decide_eq_false hz,beq_eq_false_iff_ne]
    intro e
    exact hz ((Ascii.idx_eq small).symm.trans (congrArg BitVec.toNat e))
  unfold endCode
  rw [Family.sites,ite_eq_left ⟨by kernel_rfl,by kernel_rfl⟩]
  change (act d (rv_pc% KA.fromUtf8 [13]) Ascii.enterPC ⟨r,cs⟩
    (.core (.simple (.branch .BEQ 12 0 450)))).bind _ = _
  simp only [act,Regs.core,Regs.simple,h]
  change some ((if addr size == (0:PAddr) then Ascii.resultPC else Ascii.enterPC),Model.mk r cs) = _
  simp only [eq,decide_eq_true_eq]

theorem push (h : Args s sp dst ra j size) (area : Buffer d sp dst high) (small : size < 2^64) :
    ∃ r, Family.step mask d KA.fromUtf8 s =
      some ((if size = 0 then Ascii.resultPC else Ascii.enterPC),
        Model.mk r (spill s.cells sp s.regs)) ∧ Live r sp dst ra j size := by
  cases s with
  | mk r cs =>
    let a := r.set 2 (.lit (base sp))
    have stack : r.get 2 = .lit sp := h.stack
    have sub : (r.get 2).add (.lit ((0xfa0#12).signExtend 64)) = some (.lit (base sp)) := by
      rw [stack]; rfl
    refine ⟨a,?_,h.returnAt,rfl,h.result,h.text,h.count⟩
    rw [code_eq]
    unfold code
    rw [M0.Runtime.Reloc.Family.Queries.Nop.addStep 2 0xfa0 (.lit (base sp)) sub]
    rw [storeStep .sd 2 8 88 (r.get 8) (area.spill 11) (by rfl)]
    rw [storeStep .sd 2 9 80 (r.get 9) (area.spill 10) (by rfl)]
    rw [storeStep .sd 2 18 72 (r.get 18) (area.spill 9) (by rfl)]
    rw [storeStep .sd 2 19 64 (r.get 19) (area.spill 8) (by rfl)]
    rw [storeStep .sd 2 20 56 (r.get 20) (area.spill 7) (by rfl)]
    rw [storeStep .sd 2 21 48 (r.get 21) (area.spill 6) (by rfl)]
    rw [storeStep .sd 2 22 40 (r.get 22) (area.spill 5) (by rfl)]
    rw [storeStep .sd 2 23 32 (r.get 23) (area.spill 4) (by rfl)]
    rw [storeStep .sd 2 24 24 (r.get 24) (area.spill 3) (by rfl)]
    rw [storeStep .sd 2 25 16 (r.get 25) (area.spill 2) (by rfl)]
    rw [storeStep .sd 2 26 8 (r.get 26) (area.spill 1) (by rfl)]
    rw [storeStep .sd 2 27 0 (r.get 27) (area.spill 0) (by rfl)]
    change Family.sites mask d (rv_pc% KA.fromUtf8 [13]) ⟨a,spill cs sp r⟩ endCode = _
    exact guard (r := a) h.count small

end M0.Runtime.Reloc.Family.Queries.SkipEnter.Validate
