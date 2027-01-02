import M0.Certificates.Family.Queries.FindNext.Opening.Padding.Spec

/-! The first probe shares its block with the root cursor setup.
Subsequent NOPs branch back into the middle of that same sequence. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext.RootFields.Padding
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr Source Word)
open SkipEnter (Position load move)
open SkipReturn (Slot assign)
set_option maxHeartbeats 6800000
set_option maxRecDepth 65536

variable [Stack.Window] {s t : Model} {r : Regs} {d : Data} {dt : File}
  {mask : Mask} {a : SiteInfo} {j k limit stop len : Nat}

open private M0.Runtime.Reloc.Family.Queries.SkipTail.update from M0.Certificates.Family.Queries.SkipTail.Close

private def startCode := rv_sites% KA.snapshot [enter,advance]
private def probeCode := rv_sites% KA.snapshot [probe,advance]

omit [Stack.Window] in
private theorem back8 (room : 4 ≤ len) : addr (len+4) + (-8) = addr (len-4) := by
  rw [show (-8:PAddr) = -4 + -4 by decide,←BitVec.add_assoc,SkipTail.cancel4]
  simpa only [Nat.sub_add_cancel room] using SkipTail.cancel4 (len-4)

theorem prepare {total before : PAddr} (h : Entry s a j limit total before) (room : j+4 ≤ limit) :
    ∃ t, Family.step mask d enter s = Family.step mask d probe t ∧
      Scan t a j limit ∧ t.cells = s.cells := by
  cases s with
  | mk r cs =>
    let u := r.set 27 (.lit 4)
    let v := u.set 10 (.lit (total-4))
    let w := v.set 10 (.lit (addr (limit-j+4)))
    let x := (w.set 19 (.ptr (addr j))).set 19 (.ptr (addr (j+4)))
    let t := ((x.set 11 (.lit (addr (limit-j-4)))).set 12 (.lit 0x04000000)).set 13 (.lit 7)
    have tot : u.get 23 = .lit total := h.totalReg
    have diff : v.get 25 = .lit before := h.beforeReg
    refine ⟨⟨t,cs⟩,?_,⟨⟨h.stack,h.result,h.cursor,h.device,h.path,h.width,h.remains,h.pos⟩,
      rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
    change Family.sites mask d enter ⟨r,cs⟩ startCode = _
    unfold startCode
    rw [move 27 13 (.lit 4) h.widthReg,
      assign (r:=u) (.simple (.sub 10 23 27)) 10 (.lit (total-4))
        (by rw [Regs.core,Regs.simple,tot];rfl),
      assign (r:=v) (.simple (.sub 10 10 25)) 10 (.lit (addr (limit-j+4)))
        (by rw [Regs.core,Regs.simple,diff,←h.size];rfl),
      load (r:=w) 19 2 8 (.ptr (addr j)) h.stack h.pointer.load,
      assign (.simple (.addi 19 19 4)) 19 (.ptr (addr (j+4)))
        (by rw [←SkipTail.add4];rfl),
      assign (r:=x) (.simple (.addi 11 10 0xff8)) 11 (.lit (addr (limit-j-4)))
        (by rw [←back8 (by omega : 4 ≤ limit-j)];rfl)]
    rfl

theorem read (src : Source d dt) (h : Scan s a j limit) (word : Word dt mask j k)
    (tag : k = 1 ∨ k = 3 ∨ k = 4) :
    ∃ t, Family.step mask d probe s = some (if k = 4 then advance else done,t) ∧
      Scan t a j limit ∧ t.cells = s.cells := by
  obtain ⟨one,two,three,zero⟩ := SkipTail.bytesFor src s.cells word (by omega)
  have atByte (i : BitVec 12) (n : PAddr) (eq : (4:PAddr) + i.signExtend 64 = n) :
      addr (j+4) + i.signExtend 64 = addr j+n := by
    rw [←SkipTail.add4,BitVec.add_assoc,eq]
  rw [←atByte 0xffd 1 (by decide)] at one
  rw [←atByte 0xffe 2 (by decide)] at two
  rw [←atByte 0xfff 3 (by decide)] at three
  rw [←atByte 0xffc 0 (by decide)] at zero
  cases s with
  | mk r cs =>
    change ∃ t, Family.sites mask d probe ⟨r,cs⟩ probeCode = _ ∧ _
    unfold probeCode
    rw [SkipEnter.byte .lbu 14 19 0xffd (.lit 0) one h.pointer,
      SkipEnter.byte .lbu 15 19 0xffe (.lit 0) two (by exact h.pointer),
      SkipEnter.byte .lb 16 19 0xfff (.lit (addr k)) three (by exact h.pointer),
      SkipEnter.byte .lbu 17 19 0xffc (.lit 0) zero (by exact h.pointer),
      M0.Runtime.Reloc.Family.Queries.SkipTail.update 14 0,
      M0.Runtime.Reloc.Family.Queries.SkipTail.update 15 0]
    rcases tag with rfl|rfl|rfl
    · rw [M0.Runtime.Reloc.Family.Queries.SkipTail.update 16 0x01000000,
        M0.Runtime.Reloc.Family.Queries.SkipTail.update 14 0,
        M0.Runtime.Reloc.Family.Queries.SkipTail.update 15 0x01000000,
        M0.Runtime.Reloc.Family.Queries.SkipTail.update 14 0x01000000,
        SkipEnter.Validate.branch .BNE 14 12 0x18 0x01000000 0x04000000 done advance rfl (by exact h.nop)]
      exact ⟨_,rfl,⟨⟨h.stack,h.result,h.cursor,h.device,h.path,h.width,h.remains,h.pos⟩,
        h.pointer,h.prev,h.later,h.nop,h.threshold⟩,rfl⟩
    · rw [M0.Runtime.Reloc.Family.Queries.SkipTail.update 16 0x03000000,
        M0.Runtime.Reloc.Family.Queries.SkipTail.update 14 0,
        M0.Runtime.Reloc.Family.Queries.SkipTail.update 15 0x03000000,
        M0.Runtime.Reloc.Family.Queries.SkipTail.update 14 0x03000000,
        SkipEnter.Validate.branch .BNE 14 12 0x18 0x03000000 0x04000000 done advance rfl (by exact h.nop)]
      exact ⟨_,rfl,⟨⟨h.stack,h.result,h.cursor,h.device,h.path,h.width,h.remains,h.pos⟩,
        h.pointer,h.prev,h.later,h.nop,h.threshold⟩,rfl⟩
    · rw [M0.Runtime.Reloc.Family.Queries.SkipTail.update 16 0x04000000,
        M0.Runtime.Reloc.Family.Queries.SkipTail.update 14 0,
        M0.Runtime.Reloc.Family.Queries.SkipTail.update 15 0x04000000,
        M0.Runtime.Reloc.Family.Queries.SkipTail.update 14 0x04000000,
        SkipEnter.Validate.branch .BNE 14 12 0x18 0x04000000 0x04000000 done advance rfl (by exact h.nop)]
      exact ⟨_,rfl,⟨⟨h.stack,h.result,h.cursor,h.device,h.path,h.width,h.remains,h.pos⟩,
        h.pointer,h.prev,h.later,h.nop,h.threshold⟩,rfl⟩

end M0.Runtime.Reloc.Family.Queries.FindNext.RootFields.Padding
