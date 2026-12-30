import M0.Certificates.Family.Queries.SkipEnter.Steps

/-! Reserve the recursive call frame, save the parent and check that
the stream contains at least one complete token. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipEnter
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (Source Word BytesAt Writable addr add4 cancel4 storeStep)

set_option maxHeartbeats 4400000
set_option maxRecDepth 65536

variable [Stack.Window] {mask : Mask} {d : Data} {dt : File}
  {s : Model} {r : Regs} {cs : Cells} {sp cur p n : PAddr} {caller : Value} {j len : Nat}

open private M0.Runtime.Reloc.Family.Queries.Nop.addStep from M0.Certificates.Family.Queries.Nop
open private M0.Runtime.Reloc.Family.Queries.SkipTail.update from M0.Certificates.Family.Queries.SkipTail.Close

private def prologue := rv_sites% KA.snapshot [KA.skipNode,readTag]

private theorem prologue_eq (s : Model) : Family.step mask d KA.skipNode s =
    Family.sites mask d KA.skipNode s prologue := by kernel_rfl

private theorem guard (r : Regs) (cs : Cells) (h : bcond .BLTU n 4 = false) :
    let t := (r.set 10 (.lit n)).set 12 (.lit 4)
    Family.sites mask d (rv_pc% KA.skipNode [9]) ⟨t,cs⟩
        (rv_sites% KA.snapshot [rv_pc% KA.skipNode [9],readTag]) = some (readTag,⟨t,cs⟩) := by
  intro t
  change some ((if bcond .BLTU n 4 then KA.skipNode + 0x2c6 else readTag),Model.mk t cs) = _
  rw [h]
  rfl

theorem push (frm : Frame d sp) (entry : Entry s (sp+80) cur caller)
    (left : fetch d (saved s.cells sp s.regs) .ld (.lit (cur+8)) = some (.lit (addr len)))
    (room : 4 ≤ len) (small : len < 2^64) :
    ∃ t, Family.step mask d KA.skipNode s = some (readTag,t) ∧
      t.regs.get 2 = .lit sp ∧ t.regs.get 8 = .lit cur ∧
      t.regs.get 10 = .lit (addr len) ∧ t.regs.get 11 = caller ∧
      t.cells = saved s.cells sp s.regs := by
  cases s with
  | mk r cs =>
    let a := r.set 2 (.lit sp)
    let b := a.set 8 (.lit cur)
    let t := (b.set 10 (.lit (addr len))).set 12 (.lit 4)
    have base : a.get 2 = .lit sp := rfl
    have cursor : b.get 10 = .lit cur := entry.cursor
    have frame : (r.get 2).add (.lit ((0xfb0#12).signExtend 64)) = some (.lit sp) := by
      have h : r.get 2 = .lit (sp+80) := entry.stack
      rw [h]
      change some (Value.lit (sp+80+(-80))) = _
      rw [BitVec.add_assoc,show (80:PAddr)+(-80) = 0 by decide,show sp+(0:PAddr) = sp from BitVec.add_zero sp]
    have cmp : bcond .BLTU (addr len) 4 = false := by
      simp only [bcond,BitVec.ult,addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
      exact decide_eq_false (Nat.not_lt.mpr room)
    refine ⟨⟨t,saved cs sp r⟩,?_,rfl,rfl,rfl,entry.arg,rfl⟩
    rw [prologue_eq]
    unfold prologue
    rw [M0.Runtime.Reloc.Family.Queries.Nop.addStep 2 0xfb0 (.lit sp) frame]
    rw [storeStep .sd 2 1 72 (r.get 1) frm.ra (by change (a.get 2).add _ = _;rw [base];rfl),
      storeStep .sd 2 8 64 (r.get 8) frm.s0 (by change (a.get 2).add _ = _;rw [base];rfl),
      storeStep .sd 2 9 56 (r.get 9) frm.s1 (by change (a.get 2).add _ = _;rw [base];rfl),
      storeStep .sd 2 18 48 (r.get 18) frm.s2 (by change (a.get 2).add _ = _;rw [base];rfl),
      storeStep .sd 2 19 40 (r.get 19) frm.s3 (by change (a.get 2).add _ = _;rw [base];rfl),
      move (r := a) 8 10 (.lit cur) entry.cursor]
    let rest := rv_sites% KA.snapshot [rv_pc% KA.skipNode [7],readTag]
    change Family.sites mask d (rv_pc% KA.skipNode [7]) ⟨b,saved cs sp r⟩ rest = _
    unfold rest
    rw [load (r := b) (cs := saved cs sp r) 10 10 8 (.lit (addr len)) cursor left,M0.Runtime.Reloc.Family.Queries.SkipTail.update 12 4]
    exact guard b _ cmp

end M0.Runtime.Reloc.Family.Queries.SkipEnter
