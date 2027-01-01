import M0.Certificates.Family.Queries.FindNext.Ordinary.Key

/-! The caller has no unit suffix. It stores this fact and the node-name
pointer, then tests whether a full byte comparison is necessary. -/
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

structure Info (xs : Cells) (w : Window) (j len size : Nat) : Prop extends Record xs w len size where
  plain : Slot xs (bp w+24) (.lit 0)
  text : Slot xs (bp w+40) (.ptr (addr (j+4)))

structure Choice (s : Model) (w : Window) (j len size : Nat) : Prop extends Live s w j where
  info : Info s.cells w j len size
  ptr : s.regs.get 24 = .ptr (addr (j+4))
  key : s.regs.get 26 = .lit w.key.path

def selectPC (w : Window) (size : Nat) :=
  if addr size = w.key.width then rv_pc% KA.nodeFind [167] else rv_pc% KA.nodeFind [160]

private def code := rv_sites% KA.snapshot [rv_pc% KA.nodeFind [162],rv_pc% KA.nodeFind [167]]

private def stored (w : Window) (xs : Cells) (j : Nat) :=
  (Cell.mk (offset (bp w+40)) 8 (.ptr (addr (j+4)))).put
    ((Cell.mk (offset (bp w+24)) 8 (.lit 0)).put xs)

private theorem info (h : Record xs w len size) (area : Area d w) :
    Info (stored w xs j) w j len size ∧ Kept w xs (stored w xs j) := by
  have keep : Retains w 48 xs (stored w xs j) :=
    ((Retains.refl _ _ _).below (by rw [area.atOff 24];omega)).below (by rw [area.atOff 40])
  have aligned : Slot (stored w xs j) (bp w+32) (.lit (addr (width size))) :=
    apart (apart h.aligned (.inl (by rw [area.atOff 24,area.atOff 32])))
      (.inr (by rw [area.atOff 32,area.atOff 40]))
  exact ⟨⟨⟨keep.atSlot area 48 h.saved,keep.atSlot area 56 h.count,
      ⟨keep.atSlot area 64 h.key.path,keep.atSlot area 72 h.key.width⟩,aligned⟩,
    apart (writeWord (area.word 3)) (.inr (by rw [area.atOff 24,area.atOff 40];omega)),
    writeWord (area.word 5)⟩,keep.kept area⟩

private theorem jump (s : Model) : Family.step mask d (rv_pc% KA.nodeFind [142]) s =
    some (rv_pc% KA.nodeFind [162],s) := by kernel_rfl

private theorem selectPath (h : Query s w j len size) (area : Area d w) :
    ∃ t, Family.step mask d (rv_pc% KA.nodeFind [162]) s = some (selectPC w size,t) ∧
      Choice t w j len size ∧ Kept w s.cells t.cells := by
  cases s with
  | mk r xs =>
    let a := r.set 10 (.ptr (addr (j+4)))
    let u := a.set 10 (.lit (addr size))
    have txt : r.get 24 = .ptr (addr (j+4)) := h.ptr
    have stack : r.get 2 = .lit (bp w) := h.stack
    have base : a.get 2 = .lit (bp w) := h.stack
    have maskReg : r.get 17 = .lit (-1) := h.mask
    obtain ⟨saved,kept⟩ := info (j:=j) h.record area
    refine ⟨⟨u,stored w xs j⟩,?_,⟨⟨h.stack,h.out,h.cur,h.device,h.start⟩,saved,h.ptr,h.key⟩,kept⟩
    change Family.sites mask d (rv_pc% KA.nodeFind [162]) ⟨r,xs⟩ code = _
    unfold code
    rw [storeStep .sd 2 0 24 (.lit 0) (area.word 3) (va (k:=24) stack) rfl,
      writeReg 10 (.simple (.and 10 17 24)) (.ptr (addr (j+4))) (r:=r)
        (by intros;rw [Regs.core,Regs.simple,maskReg,txt];rfl),
      storeStep .sd 2 10 40 (.ptr (addr (j+4))) (area.word 5) (va (k:=40) base) rfl]
    have count : Slot (stored w xs j) (bp w+56) (.lit (addr size)) := saved.count
    erw [load (r:=a) 10 2 56 (.lit (addr size)) h.stack count.load,
      branch (r:=u) .BNE 10 11 0x1ff2 (addr size) _ (rv_pc% KA.nodeFind [160])
        (rv_pc% KA.nodeFind [167]) rfl h.widthReg]
    have splitPC : (if bcond .BNE (addr size) w.key.width then rv_pc% KA.nodeFind [160]
        else rv_pc% KA.nodeFind [167]) = selectPC w size := by
      simp only [selectPC,bcond,bne_iff_ne]
      by_cases eq : addr size = w.key.width <;> simp [eq]
    rw [splitPC]

theorem choose (h : Query s w j len size) (area : Area d w) :
    ∃ t, Family.run mask d (rv_pc% KA.nodeFind [142]) s 2 = some (selectPC w size,t) ∧
      Choice t w j len size ∧ Kept w s.cells t.cells := by
  obtain ⟨t,path,ok,keep⟩ := selectPath (mask:=mask) h area
  exact ⟨t,by rw [Family.run,jump,Option.bind_some,Family.run,path];rfl,ok,keep⟩

end M0.Runtime.Reloc.Family.Queries.FindNext.Ordinary
