import M0.Certificates.Family.Queries.FindNext.Ordinary.Advance

/-! Update the stream after the node name. The saved length and start
register allow a later mismatch to undo both writes before skipping the node. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext.Ordinary
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr Writable storeStep)
open SkipReturn (Slot assign)
open SkipEnter (load move)
open SkipReturn.Search (slot value)
open Pattern (Arg Params)
set_option maxHeartbeats 5800000
set_option maxRecDepth 65536

variable [Stack.Window] {img : Image} {dt : File} {mask : Mask} {w : Window} {d : Data}
  {j limit len n m k size : Nat} {s t u : Model} {r : Regs} {xs ys zs : Cells}
  {p a : PAddr} {v : Value} {name : Fdt.Name}

open SkipEnter.Validate (branch writeReg)

structure Record (xs : Cells) (w : Window) (len size : Nat) : Prop where
  saved : Slot xs (bp w+48) (.lit (addr len))
  count : Slot xs (bp w+56) (.lit (addr size))
  key : Saved xs w
  aligned : Slot xs (bp w+32) (.lit (addr (width size)))

structure Inspect (s : Model) (w : Window) (j len size : Nat) : Prop extends Live s w j where
  record : Record s.cells w len size
  ptr : s.regs.get 24 = .ptr (addr (j+4))
  mask : s.regs.get 17 = .lit (-1)
  widthReg : s.regs.get 11 = .lit w.key.width

private def storeCode := rv_sites% KA.snapshot [rv_pc% KA.nodeFind [118],rv_pc% KA.nodeFind [131]]

private def written (w : Window) (xs : Cells) (p n k : PAddr) :=
  (Cell.mk (offset (bp w+32)) 8 (.lit k)).put
    ((Cell.mk (offset (w.cursor+8)) 8 (.lit n)).put
      ((Cell.mk (offset (bp w+16)) 8 (.lit n)).put
        ((Cell.mk (offset (w.cursor+0)) 8 (.ptr p)).put
          ((Cell.mk (offset (bp w+8)) 8 (.ptr p)).put xs))))

private theorem keepWritten {k : PAddr} (area : Area d w) :
    Retains w 40 xs (written w xs p a k) := by
  unfold written
  apply Retains.below _ (by rw [area.atOff 32])
  apply Retains.past _ (by have := area.ordered;omega)
  apply Retains.below _ (by rw [area.atOff 16];omega)
  apply Retains.past _ (by omega)
  exact (Retains.refl _ _ _).below (by rw [area.atOff 8];omega)

theorem store (h : Planned s w j len size) (area : Area d w)
    (short : w.key.width.toNat ≤ 15) :
    ∃ t, Family.step mask d (rv_pc% KA.nodeFind [118]) s = some (rv_pc% KA.nodeFind [131],t) ∧
      Inspect t w j len size ∧ Kept w s.cells t.cells := by
  have bound : bcond .BLTU 15 w.key.width = false := by
    change decide ((15:PAddr).toNat < _) = false
    exact decide_eq_false (Nat.not_lt.mpr short)
  cases s with
  | mk r xs =>
    let z := addr (width size)
    let a := r.set 12 (.lit z)
    let b := a.set 24 (.ptr (addr (j+4)))
    let c := b.set 12 (.lit (addr len - z))
    let e := c.set 17 (.lit (-1))
    let f := e.set 10 (.lit (addr len - z - 0))
    let g := f.set 12 (.lit (rest len size))
    let u := g.set 10 (.lit 15)
    let ys := written w xs (afterName j size) (rest len size) z
    have keep : Retains w 40 xs ys := keepWritten area
    have stack : u.get 2 = .lit (bp w) := h.stack
    have cur : u.get 9 = .lit w.cursor := h.cur
    refine ⟨⟨u,ys⟩,?_,⟨⟨h.stack,h.out,h.cur,h.device,h.start⟩,
      ⟨keep.atSlot area 48 h.saved,keep.atSlot area 56 h.count,
       ⟨keep.atSlot area 64 h.key.path,keep.atSlot area 72 h.key.width⟩,
       writeWord (area.word 4)⟩,rfl,rfl,h.widthReg⟩,keep.kept area⟩
    change Family.sites mask d (rv_pc% KA.nodeFind [118]) ⟨r,xs⟩ storeCode = _
    unfold storeCode
    rw [move 12 14 (.lit z) h.aligned,
      load (r:=a) 24 2 168 (.ptr (addr (j+4))) h.stack h.ptr.load,
      writeReg (r:=b) 12 (.simple (.sub 12 23 12)) (.lit (addr len - z))
        (by intros;rw [Regs.core,Regs.simple,show b.get 23 = .lit (addr len) from h.total];rfl),
      writeReg (r:=c) 17 (.simple (.addi 17 10 0xfff)) (.lit (-1))
        (by intros;rw [Regs.core,Regs.simple,show c.get 10 = .lit 0 from h.zero];rfl),
      writeReg (r:=e) 10 (.simple (.sub 10 12 25)) (.lit (addr len - z - 0))
        (by intros;rw [Regs.core,Regs.simple,show e.get 25 = .lit 0 from h.pad];rfl),
      writeReg 12 (.simple (.addi 12 10 0xffc)) (.lit (rest len size)) (by intros;rfl),
      writeReg 10 (.simple (.addi 10 0 15)) (.lit 15) (by intros;rfl)]
    rw [storeStep .sd 2 13 8 (.ptr (afterName j size)) (area.word 1) (va (k:=8) stack) h.pos,
      storeStep .sd 9 13 0 (.ptr (afterName j size)) area.ptr (va (k:=0) cur) h.pos,
      storeStep .sd 2 12 16 (.lit (rest len size)) (area.word 2) (va (k:=16) stack) rfl,
      storeStep .sd 9 12 8 (.lit (rest len size)) area.left (va (k:=8) cur) rfl,
      storeStep .sd 2 14 32 (.lit z) (area.word 4) (va (k:=32) stack) h.aligned,
      branch (r:=u) .BLTU 10 11 38 15 _ (rv_pc% KA.nodeFind [143]) (rv_pc% KA.nodeFind [131])
        rfl h.widthReg,bound]
    rfl

end M0.Runtime.Reloc.Family.Queries.FindNext.Ordinary
