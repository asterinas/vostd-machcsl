import M0.Certificates.Family.Queries.FindNext.Opening.Spec
import M0.Certificates.Family.Queries.FindNext.Ordinary.Advance

/-! Decode the four-byte root property tag and call the same
`NodeProperty::parse` used by `skip_current_node`, with a different ABI. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext.RootFields
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr Source Word)
open SkipEnter (Position load move)
open SkipProperty (ABI)
set_option maxHeartbeats 6400000
set_option maxRecDepth 65536

variable [Stack.Window] {s t : Model} {r : Regs} {d : Data} {dt : File}
  {mask : Mask} {a : SiteInfo} {j k limit stop len : Nat}

open private M0.Runtime.Reloc.Family.Queries.SkipTail.update from M0.Certificates.Family.Queries.SkipTail.Close

private def testCode := rv_sites% KA.snapshot [test,call]
private def callCode := rv_sites% KA.snapshot [call,back]
private def backCode := rv_sites% KA.snapshot [back,rv_pc% KA.nodeFind [329]]

theorem inspect (src : Source d dt) (h : Live s a)
    (pos : Position s.cells a.cursor j len) (word : Word dt mask j k)
    (tag : k = 1 ∨ k = 3) :
    ∃ t, Family.step mask d test s = some (if k = 3 then call else child,t) ∧
      Live t a ∧ t.cells = s.cells ∧ parentSlice t.regs = parentSlice s.regs := by
  obtain ⟨one,two,three,zero⟩ := SkipTail.bytesFor src s.cells word (by omega)
  cases s with
  | mk r cs =>
    change ∃ t, Family.sites mask d test ⟨r,cs⟩ testCode = _ ∧ _
    unfold testCode
    rw [load 10 9 0 (.ptr (addr j)) h.cursor pos.ptr.load,
      SkipEnter.byte .lbu 11 10 1 (.lit 0) one,SkipEnter.byte .lbu 12 10 2 (.lit 0) two,
      SkipEnter.byte .lb 13 10 3 (.lit (addr k)) three,SkipEnter.byte .lbu 10 10 0 (.lit 0) zero,
      M0.Runtime.Reloc.Family.Queries.SkipTail.update 11 0,M0.Runtime.Reloc.Family.Queries.SkipTail.update 12 0]
    rcases tag with rfl|rfl
    · rw [M0.Runtime.Reloc.Family.Queries.SkipTail.update 13 0x01000000,M0.Runtime.Reloc.Family.Queries.SkipTail.update 10 0,M0.Runtime.Reloc.Family.Queries.SkipTail.update 12 0x01000000,
        M0.Runtime.Reloc.Family.Queries.SkipTail.update 10 0x01000000,SkipEnter.Validate.branch .BNE 10 20 0x1a 0x01000000 0x03000000
          child call rfl (by exact h.prop)]
      exact ⟨_,rfl,⟨h.stack,h.result,h.cursor,h.device,h.prop,h.bound,h.path,h.width⟩,rfl,rfl⟩
    · rw [M0.Runtime.Reloc.Family.Queries.SkipTail.update 13 0x03000000,M0.Runtime.Reloc.Family.Queries.SkipTail.update 10 0,M0.Runtime.Reloc.Family.Queries.SkipTail.update 12 0x03000000,
        M0.Runtime.Reloc.Family.Queries.SkipTail.update 10 0x03000000,SkipEnter.Validate.branch .BNE 10 20 0x1a 0x03000000 0x03000000
          child call rfl (by exact h.prop)]
      exact ⟨_,rfl,⟨h.stack,h.result,h.cursor,h.device,h.prop,h.bound,h.path,h.width⟩,rfl,rfl⟩

theorem invoke (h : Live s a) :
    ∃ t, Family.step mask d call s = some (KA.nodeProperty,t) ∧
      SkipProperty.Call t (sp a) a.cursor (abi a (s.regs.get 19)) ∧
      t.cells = s.cells ∧ t.regs.get 19 = s.regs.get 19 := by
  cases s with
  | mk r cs =>
    let u := r.set 10 (.lit (sp a+160))
    let v := u.set 11 (.lit a.cursor)
    let t := ((v.set 12 (.lit KA.deviceTree)).set 1 (.lit ((rv_pc% KA.nodeFind [325])+(-4096)))).set 1 (.lit back)
    refine ⟨⟨t,cs⟩,?_,⟨⟨h.stack,rfl,h.result,h.cursor,h.device,rfl⟩,rfl,rfl,rfl⟩,rfl,rfl⟩
    have stack : r.get 2 = .lit (sp a) := h.stack
    change Family.sites mask d call ⟨r,cs⟩ callCode = _
    unfold callCode
    rw [SkipEnter.Validate.writeReg 10 (.simple (.addi 10 2 160)) (.lit (sp a+160))
      (by intros; rw [Regs.core,Regs.simple,stack];rfl),
      move (r := u) 11 9 (.lit a.cursor) h.cursor,move (r := v) 12 18 (.lit KA.deviceTree) h.device]
    rfl

theorem reload (h : Live s a) (pos : Position s.cells a.cursor j len)
    (room : 4 ≤ len) (small : len < 2^64) :
    ∃ t, Family.step mask d back s = some (test,t) ∧
      Live t a ∧ t.cells = s.cells ∧ parentSlice t.regs = parentSlice s.regs := by
  cases s with
  | mk r cs =>
    let t := r.set 10 (.lit (addr len))
    have branch : bcond .BLTU (addr 3) (addr len) = true := by
      exact (Ascii.ult (x:=3) (by decide) small).trans (decide_eq_true (by omega))
    refine ⟨⟨t,cs⟩,?_,⟨h.stack,h.result,h.cursor,h.device,h.prop,h.bound,h.path,h.width⟩,rfl,rfl⟩
    change Family.sites mask d back ⟨r,cs⟩ backCode = _
    unfold backCode
    rw [load 10 9 8 (.lit (addr len)) h.cursor pos.left.load,
      SkipEnter.Validate.branch (r:=t) .BLTU 21 10 0x1fce (addr 3) (addr len)
        test (rv_pc% KA.nodeFind [329]) h.bound rfl,branch]
    rfl

end M0.Runtime.Reloc.Family.Queries.FindNext.RootFields
