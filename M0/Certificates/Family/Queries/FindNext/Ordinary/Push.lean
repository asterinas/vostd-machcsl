import M0.Certificates.Family.Queries.FindNext.Ordinary.Spill

/-! The next iterator is fresh. Its high flag byte is zero and forces
the normal branch even when the node name itself contains '@'. -/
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

open SkipEnter.Validate (writeReg)
private def code := rv_sites% KA.snapshot [KA.splitNext,rv_pc% KA.splitNext [16]]
private def flagCode := rv_sites% KA.snapshot [rv_pc% KA.splitNext [14],rv_pc% KA.splitNext [16]]

private theorem flag (h : r.get 10 = .lit (bp w+160)) (space : Space d w)
    (frame : Frame (bp w) (fields j size) xs) :
    Family.sites mask d (rv_pc% KA.splitNext [14]) ⟨r,xs⟩ flagCode =
      some (rv_pc% KA.splitNext [18],Model.mk (r.set 10 (.lit 0)) xs) := by
  have read : fetch d xs .lbu (.lit (bp w+225)) = some (.lit 0) :=
    frame.byte (k:=28) (word:=1) (bytes:=2) (n:=1) space.snd
      List.mem_cons_self space.adjacent (by decide)
  have add : bp w+160+((65#12).signExtend 64) = bp w+225 := by rw [BitVec.add_assoc];rfl
  unfold flagCode
  rw [loadByte 10 10 65 0 h add read]
  rfl

theorem push (h : Entry s w j size) (space : Space d w) :
    ∃ t, Family.step mask d KA.splitNext s = some (rv_pc% KA.splitNext [18],t) ∧
      Inside t s.regs w j size ∧ Still w s.cells t.cells := by
  cases s with
  | mk r xs =>
    let a := r.set 2 (.lit (base w))
    let u := a.set 8 (.lit (bp w+160))
    let ys := plant (base w) (spills r) xs
    have stack : r.get 2 = .lit (bp w) := h.stack
    obtain ⟨save,frame,keep⟩ := pushFrames (r:=r) space.toArea h.frame
    refine ⟨⟨u.set 10 (.lit 0),ys⟩,?_,⟨rfl,rfl,frame,save⟩,keep⟩
    change Family.sites mask d KA.splitNext ⟨r,xs⟩ code = _
    unfold code
    rw [writeReg 2 (.simple (.addi 2 2 0xfa0)) (.lit (base w)) (r:=r)
      (by intros;rw [Regs.core,Regs.simple,stack];rfl)]
    rw [storeStep (r:=a) .sd 2 1 88 (r.get 1) (space.utf.spill 11) (by rfl) rfl]
    rw [storeStep (r:=a) .sd 2 8 80 (r.get 8) (space.utf.spill 10) (by rfl) rfl]
    rw [storeStep (r:=a) .sd 2 9 72 (r.get 9) (space.utf.spill 9) (by rfl) rfl]
    rw [storeStep (r:=a) .sd 2 18 64 (r.get 18) (space.utf.spill 8) (by rfl) rfl]
    rw [storeStep (r:=a) .sd 2 19 56 (r.get 19) (space.utf.spill 7) (by rfl) rfl]
    rw [storeStep (r:=a) .sd 2 20 48 (r.get 20) (space.utf.spill 6) (by rfl) rfl]
    rw [storeStep (r:=a) .sd 2 21 40 (r.get 21) (space.utf.spill 5) (by rfl) rfl]
    rw [storeStep (r:=a) .sd 2 22 32 (r.get 22) (space.utf.spill 4) (by rfl) rfl]
    rw [storeStep (r:=a) .sd 2 23 24 (r.get 23) (space.utf.spill 3) (by rfl) rfl]
    rw [storeStep (r:=a) .sd 2 24 16 (r.get 24) (space.utf.spill 2) (by rfl) rfl]
    rw [storeStep (r:=a) .sd 2 25 8 (r.get 25) (space.utf.spill 1) (by rfl) rfl]
    rw [storeStep (r:=a) .sd 2 26 0 (r.get 26) (space.utf.spill 0) (by rfl) rfl]
    rw [move (r:=a) 8 10 (.lit (bp w+160)) h.ptr]
    change Family.sites mask d (rv_pc% KA.splitNext [14]) ⟨u,ys⟩ flagCode = _
    exact flag (r:=u) h.ptr space frame

end M0.Runtime.Reloc.Family.Queries.FindNext.Ordinary
