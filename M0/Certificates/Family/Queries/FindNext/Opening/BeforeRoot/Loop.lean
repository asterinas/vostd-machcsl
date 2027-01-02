import M0.Certificates.Family.Queries.FindNext.Opening.BeforeRoot.Probe

/-! A NOP changes the pending displacement and the remaining length,
without moving the saved cursor. The final BEGIN_NODE supplies both
the offset held in s9 and the actual pointer held in s5. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext.RootFields.BeforeRoot
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr Source Word)
open SkipEnter (Position load move)
open SkipReturn (Slot assign)
set_option maxHeartbeats 6800000
set_option maxRecDepth 65536

variable [Stack.Window] {s t : Model} {r : Regs} {d : Data} {dt : File}
  {mask : Mask} {a : SiteInfo} {start j k limit stop len : Nat}

open Padding (Pads)

open private M0.Runtime.Reloc.Family.Queries.SkipTail.update from M0.Certificates.Family.Queries.SkipTail.Close

private def advanceCode := rv_sites% KA.snapshot [advance,rv_pc% KA.nodeFind [64]]
private def checkCode := rv_sites% KA.snapshot [check,beginName]

omit [Stack.Window] in
private theorem decrease (n : PAddr) : (-n+4)+(-4) = -n := by
  rw [←BitVec.sub_eq_add_neg,BitVec.add_sub_cancel]

omit [Stack.Window] in
theorem adjusted (lower : start ≤ j) (bound : j ≤ limit) :
    addr (limit-start) + (-addr (j-start)) = addr (limit-j) := by
  rw [←BitVec.sub_eq_add_neg,show limit-start = (limit-j)+(j-start) by omega]
  unfold addr
  rw [BitVec.ofNat_add,BitVec.add_sub_cancel]

theorem skip (h : Seen s start j limit 4) (lower : start ≤ j)
    (room : j+8 ≤ limit) (small : limit < 2^63) :
    ∃ t, Family.step mask d advance s = some (probe,t) ∧
      Scan t start (j+4) limit ∧ Stable s t := by
  have back : bcond .BLT 7 (addr (limit-j)) = true := by
    have x := SkipTail.enough (len:=limit-j) (by omega) (by omega)
    simp [bcond] at x ⊢
    exact x
  cases s with
  | mk r cs =>
    let u := r.set 12 (.lit (-addr (j-start)))
    let v := u.set 17 (.lit (addr (limit-j)))
    let w := v.set 27 (.lit (addr (limit-j-4-4)))
    let x := w.set 16 (.lit (addr (j-start+4)))
    refine ⟨⟨x,cs⟩,?_,⟨h.total,?_,h.base,h.nop,h.room,?_,?_⟩,?_⟩
    · change Family.sites mask d advance ⟨r,cs⟩ advanceCode = _
      unfold advanceCode
      rw [assign (.simple (.addi 12 12 0xffc)) 12 (.lit (-addr (j-start)))
            (by
              rw [Regs.core,Regs.simple,show r.get 12 = _ from h.previous]
              conv => rhs; rw [←decrease (addr (j-start))]
              rfl),
          assign (r:=u) (.simple (.add 17 23 12)) 17 (.lit (addr (limit-j)))
            (by rw [Regs.core,Regs.simple,show u.get 23 = _ from h.total,
              ←adjusted lower (by omega : j ≤ limit)];rfl),
          assign (r:=v) (.simple (.addi 27 27 0xffc)) 27 (.lit (addr (limit-j-4-4)))
            (by rw [Regs.core,Regs.simple,show v.get 27 = _ from h.left,
              ←minus (by omega : 4 ≤ limit-j-4)];rfl),
          assign (r:=w) (.simple (.addi 16 25 4)) 16 (.lit (addr (j-start+4)))
            (by rw [Regs.core,Regs.simple,show w.get 25 = _ from h.consumed,
              ←SkipTail.add4 (j-start)];rfl),
          SkipEnter.Validate.branch (r:=x) .BLT 15 17 0x1fc8 7 (addr (limit-j)) probe
            (rv_pc% KA.nodeFind [64]) h.room rfl,back]
      rfl
    · rw [←Nat.sub_sub limit j 4];rfl
    · rw [show j+4-start = j-start+4 by omega,←SkipTail.add4,
        BitVec.neg_add,BitVec.sub_add_cancel];rfl
    · rw [show j+4-start = j-start+4 by omega];rfl
    dsimp only [x,w,v,u]
    keep_scan

theorem root (h : Seen s start j limit 1) :
    ∃ t, Family.step mask d check s = some (beginName,t) ∧
      Current t start j limit ∧ Stable s t := by
  cases s with
  | mk r cs =>
    let v := r.set 12 (.lit 0x01000000)
    refine ⟨⟨v,cs⟩,?_,⟨h.total,h.left,h.pointer,h.consumed⟩,?_⟩
    · change Family.sites mask d check ⟨r,cs⟩ checkCode = _
      unfold checkCode
      rw [M0.Runtime.Reloc.Family.Queries.SkipTail.update 12 0x01000000,
        SkipEnter.Validate.branch (r:=v) .BNE 16 12 0x50 0x01000000 0x01000000
          (rv_pc% KA.nodeFind [91]) beginName h.tag rfl]
      rfl
    dsimp only [v]
    keep_scan

end M0.Runtime.Reloc.Family.Queries.FindNext.RootFields.BeforeRoot
