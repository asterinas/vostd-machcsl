import M0.Certificates.Family.Queries.FindNext.Opening.Padding.Probe

/-! The nop path writes both words of the stream and performs a signed
length check. The other path records the root's own parent slice. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext.RootFields.Padding
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr Source Word)
open SkipEnter (Position load move)
open SkipReturn (Slot assign)
set_option maxHeartbeats 6800000
set_option maxRecDepth 65536

variable [Stack.Window] {s t : Model} {r : Regs} {d : Data} {dt : File}
  {mask : Mask} {a : SiteInfo} {j k limit stop len : Nat}

open private M0.Runtime.Reloc.Family.Queries.SkipReturn.putSelf M0.Runtime.Reloc.Family.Queries.SkipReturn.Slot.save from M0.Certificates.Family.Queries.SkipReturn.Memory

private def advanceCode := rv_sites% KA.snapshot [advance,rv_pc% KA.nodeFind [306]]
private def finishCode := rv_sites% KA.snapshot [done,test]

omit [Stack.Window] in
private theorem subtract (room : 4 ≤ len) : addr len + (-4) = addr (len-4) := by
  simpa only [Nat.sub_add_cancel room] using SkipTail.cancel4 (len-4)

theorem write (h : Scan s a j limit) (frm : Space d a) (room : j+8 ≤ limit)
    (small : limit < 2^63) :
    ∃ t, Family.step mask d advance s = some (probe,t) ∧
      Scan t a (j+4) limit ∧ Saved s t a := by
  have area := frm.area (.lit 0)
  have back : bcond .BLT 7 (addr (limit-j)) = true := by
    have x := SkipTail.enough (len:=limit-j) (by omega) (by omega)
    simp [bcond] at x ⊢
    exact x
  cases s with
  | mk r cs =>
    let u := r.set 26 (.lit (addr (limit-j-4)))
    let v := u.set 10 (.lit (addr (limit-j)))
    let w := v.set 11 (.lit (addr (limit-j-4-4)))
    let x := w.set 19 (.ptr (addr (j+4+4)))
    let ys := SkipTail.saved cs a.cursor (addr (j+4)) (addr (limit-j-4))
    have cur : u.get 9 = .lit a.cursor := h.cursor
    have pos : Position ys a.cursor (j+4) (limit-j-4) := by
      refine ⟨Slot.put (M0.Runtime.Reloc.Family.Queries.SkipReturn.putSelf area.base.pointer)
        _ ?_,M0.Runtime.Reloc.Family.Queries.SkipReturn.putSelf area.base.length⟩
      simp only [Cell.disjoint,Bool.or_eq_true,decide_eq_true_eq]
      have := area.stream
      omega
    refine ⟨⟨x,ys⟩,?_,?_,fun _ _ _ clear old =>
      M0.Runtime.Reloc.Family.Queries.SkipReturn.Slot.save old clear⟩
    · change Family.sites mask d advance ⟨r,cs⟩ advanceCode = _
      unfold advanceCode
      rw [assign (.simple (.addi 26 26 0xffc)) 26 (.lit (addr (limit-j-4)))
            (by rw [Regs.core,Regs.simple,show r.get 26 = _ from h.remains,
              ←subtract (by omega : 4 ≤ limit-j)];rfl),
          SkipTail.storeStep (r:=u) .sd 9 19 0 (.ptr (addr (j+4)))
            area.base.pointer (by rw [cur];rfl) h.pointer,
          SkipTail.storeStep (r:=u) .sd 9 11 8 (.lit (addr (limit-j-4)))
            area.base.length (by rw [cur];rfl) (by exact h.later),
          assign (r:=u) (.simple (.addi 10 10 0xffc)) 10 (.lit (addr (limit-j)))
            (by rw [Regs.core,Regs.simple,show u.get 10 = _ from h.prev,←SkipTail.cancel4 (limit-j)];rfl),
          assign (r:=v) (.simple (.addi 11 11 0xffc)) 11 (.lit (addr (limit-j-4-4)))
            (by rw [Regs.core,Regs.simple,show v.get 11 = _ from h.later,
              ←subtract (by omega : 4 ≤ limit-j-4)];rfl),
          assign (r:=w) (.simple (.addi 19 19 4)) 19 (.ptr (addr (j+4+4)))
            (by rw [Regs.core,Regs.simple,show w.get 19 = _ from h.pointer,←SkipTail.add4 (j+4)];rfl),
          SkipEnter.Validate.branch (r:=x) .BLT 13 10 0x1fce 7 (addr (limit-j)) probe
            (rv_pc% KA.nodeFind [306]) h.threshold rfl,back]
      rfl
    · refine ⟨⟨h.stack,h.result,h.cursor,h.device,h.path,h.width,?_,?_⟩,
        rfl,?_,?_,h.nop,h.threshold⟩
      · rw [←Nat.sub_sub];rfl
      · rw [←Nat.sub_sub];exact pos
      · rw [show limit-(j+4)+4 = limit-j by omega];rfl
      rw [←Nat.sub_sub limit j 4];rfl

theorem finish (h : Scan s a j limit) :
    ∃ t, Family.step mask d done s = some (test,t) ∧
      Live t a ∧ Position t.cells a.cursor j (limit-j) ∧
      parentSlice t.regs = (.ptr (addr j),.lit (addr (limit-j))) ∧
      Saved s t a := by
  cases s with
  | mk r cs =>
    let x := ((r.set 19 (.ptr (addr j))).set 20 (.lit 0x03000000)).set 21 (.lit 3)
    refine ⟨⟨x,cs⟩,?_,⟨h.stack,h.result,h.cursor,h.device,rfl,rfl,h.path,h.width⟩,h.pos,
      Prod.ext rfl h.remains,fun _ _ _ _ old => old⟩
    change Family.sites mask d done ⟨r,cs⟩ finishCode = _
    unfold finishCode
    rw [assign (.simple (.addi 19 19 0xffc)) 19 (.ptr (addr j))
      (by rw [Regs.core,Regs.simple,show r.get 19 = _ from h.pointer,←SkipTail.cancel4 j];rfl)]
    rfl

end M0.Runtime.Reloc.Family.Queries.FindNext.RootFields.Padding
