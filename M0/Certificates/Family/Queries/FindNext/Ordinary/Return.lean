import M0.Certificates.Family.Queries.FindNext.Ordinary.Update

/-! Return the split result and restore the caller's stack and saved
registers, including the flag from its optional full-name comparison. -/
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

structure Returned (s : Model) (w : Window) (j len size n : Nat) : Prop extends Splitting s w j len size where
  ptr : s.regs.get 10 = .ptr (addr (j+4))
  count : s.regs.get 11 = .lit (addr n)

private def restored (r orig : Regs) :=
  let v := r.set 1 (orig.get 1)
  let v := v.set 8 (orig.get 8)
  let v := v.set 9 (orig.get 9)
  let v := v.set 18 (orig.get 18)
  let v := v.set 19 (orig.get 19)
  let v := v.set 20 (orig.get 20)
  let v := v.set 21 (orig.get 21)
  let v := v.set 22 (orig.get 22)
  let v := v.set 23 (orig.get 23)
  let v := v.set 24 (orig.get 24)
  let v := v.set 25 (orig.get 25)
  let v := v.set 26 (orig.get 26)
  v

private def popCode := rv_sites% KA.snapshot [release,rv_pc% KA.splitNext [101]]
private def tailCode := rv_sites% KA.snapshot [rv_pc% KA.splitNext [99],rv_pc% KA.splitNext [101]]

private theorem loadSaved (area : Area d w) (h : Frame (base w) (spills r) xs)
    (idx : Nat) (reg : BitVec 5) (ok : idx < 12 := by decide)
    (mem : Field.mk idx 8 (r.get reg) ∈ spills r := by simp [spills]) :
    Slot xs (base w + addr (idx*8)) (r.get reg) :=
  h.read (spillWritable area ⟨idx,ok⟩) mem

private theorem tail (ra : r.get 1 = .lit splitRet) (stack : r.get 2 = .lit (base w)) :
    Family.sites mask d (rv_pc% KA.splitNext [99]) ⟨r,xs⟩ tailCode =
      some (splitRet,Model.mk (r.set 2 (.lit (bp w))) xs) := by
  have ret : (r.set 2 (.lit (bp w))).get 1 = .lit splitRet := ra
  have plus : base w + (96 : BitVec 12).signExtend 64 = bp w := by
    change bp w+(-96)+96 = _
    rw [BitVec.add_assoc,show (-96:PAddr)+96 = 0 by decide]
    exact BitVec.add_zero _
  unfold tailCode
  rw [writeReg 2 (.simple (.addi 2 2 96)) (.lit (bp w)) (r:=r)
    (by intros;rw [Regs.core,Regs.simple,stack,Value.add,plus])]
  rw [Family.sites,ite_eq_left ⟨by kernel_rfl,by kernel_rfl⟩]
  change (act d (rv_pc% KA.splitNext [100]) (rv_pc% KA.splitNext [101]) ⟨r.set 2 (.lit (bp w)),xs⟩
    (.core (.jalr 0 1 0))).bind _ = _
  simp only [act,Regs.core,ret]
  rfl

private theorem restore (h : Done s r w j n) (area : Area d w) (ra : r.get 1 = .lit splitRet) :
    Family.step mask d release s =
      some (splitRet,⟨(restored s.regs r).set 2 (.lit (bp w)),s.cells⟩) := by
  cases s with
  | mk u xs =>
    change Family.sites mask d release ⟨u,xs⟩ popCode = _
    unfold popCode
    rw [load (a:=base w) 1 2 88 (r.get 1) (by exact h.stack)
      (by exact (loadSaved area h.saved 11 1).load)]
    rw [load (a:=base w) 8 2 80 (r.get 8) (by exact h.stack)
      (by exact (loadSaved area h.saved 10 8).load)]
    rw [load (a:=base w) 9 2 72 (r.get 9) (by exact h.stack)
      (by exact (loadSaved area h.saved 9 9).load)]
    rw [load (a:=base w) 18 2 64 (r.get 18) (by exact h.stack)
      (by exact (loadSaved area h.saved 8 18).load)]
    rw [load (a:=base w) 19 2 56 (r.get 19) (by exact h.stack)
      (by exact (loadSaved area h.saved 7 19).load)]
    rw [load (a:=base w) 20 2 48 (r.get 20) (by exact h.stack)
      (by exact (loadSaved area h.saved 6 20).load)]
    rw [load (a:=base w) 21 2 40 (r.get 21) (by exact h.stack)
      (by exact (loadSaved area h.saved 5 21).load)]
    rw [load (a:=base w) 22 2 32 (r.get 22) (by exact h.stack)
      (by exact (loadSaved area h.saved 4 22).load)]
    rw [load (a:=base w) 23 2 24 (r.get 23) (by exact h.stack)
      (by exact (loadSaved area h.saved 3 23).load)]
    rw [load (a:=base w) 24 2 16 (r.get 24) (by exact h.stack)
      (by exact (loadSaved area h.saved 2 24).load)]
    rw [load (a:=base w) 25 2 8 (r.get 25) (by exact h.stack)
      (by exact (loadSaved area h.saved 1 25).load)]
    rw [load (a:=base w) 26 2 0 (r.get 26) (by exact h.stack)
      (by exact (loadSaved area h.saved 0 26).load)]
    change Family.sites mask d (rv_pc% KA.splitNext [99]) ⟨restored u r,xs⟩ tailCode = _
    exact tail (r:=restored u r) ra h.stack

theorem pop (entry : Entry s w j size) (live : Live s w j) (flag : ∃ z, s.regs.get 26 = .lit z)
    (out : Done t s.regs w j n) (area : Area d w) (info : Info t.cells w j len size) :
    ∃ u, Family.step mask d release t = some (splitRet,u) ∧
      Returned u w j len size n ∧ u.cells = t.cells := by
  refine ⟨_,restore (mask:=mask) out area entry.ra,
    ⟨⟨⟨rfl,live.out,live.cur,live.device,live.start⟩,info,flag⟩,out.ptr,out.count⟩,rfl⟩

end M0.Runtime.Reloc.Family.Queries.FindNext.Ordinary
