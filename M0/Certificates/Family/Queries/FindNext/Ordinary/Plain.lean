import M0.Certificates.Family.Queries.FindNext.Ordinary.Update

/-! Without a delimiter, split::next marks the iterator as consumed and
returns a slice spanning the whole name. -/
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
open private M0.Runtime.Reloc.Family.Queries.FindNext.Ordinary.sameOffset
  from M0.Certificates.Family.Queries.FindNext.Ordinary.Delimiter

private def code := rv_sites% KA.snapshot [rv_pc% KA.splitNext [73],release]
private def tailCode := rv_sites% KA.snapshot [rv_pc% KA.splitNext [74],release]

private theorem tail (h : PatternByte s r w j size) (space : Space d w) :
    ∃ t, Family.sites mask d (rv_pc% KA.splitNext [74]) ⟨s.regs,update w s.cells (addr size)⟩ tailCode =
      some (release,t) ∧ Done t r w j size ∧ Still w s.cells t.cells := by
  obtain ⟨held,keep⟩ := cursor h.toInside space.toArea (addr size)
  let xs := update w s.cells (addr size)
  have flag : fetch d xs .lbu (.lit (bp w+224)) = some (.lit 1) :=
    held.slots.byte (a:=bp w+224) (k:=28) (bytes:=2) (word:=1) (n:=0) space.fst
      (by simp [metadata]) (M0.Runtime.Reloc.Family.Queries.FindNext.Ordinary.sameOffset w 224 28 rfl) (by decide)
  have off : bp w+160 + (64#12).signExtend 64 = bp w+224 := by rw [BitVec.add_assoc];rfl
  let a := s.regs.set 10 (.lit 0)
  let b := a.set 11 (.lit (addr size))
  let c := b.set 12 (.lit 1)
  let e := c.set 13 (.lit (addr size ^^^ 0))
  let neq : PAddr := if (0:PAddr).ult (addr size ^^^ 0) then 1 else 0
  let f := e.set 13 (.lit neq)
  let g := f.set 12 (.lit 1)
  let u := g.set 13 (.lit 1)
  let t := u.set 12 (.lit 0x8000000000000000)
  let v := t.set 20 (.ptr (addr (j+4)))
  let x := v.set 12 (.lit (-1))
  let y := x.set 11 (.lit (addr size))
  let z := y.set 10 (.ptr (addr (j+4)))
  let ys := (Cell.mk (offset (bp w+225)) 1 (.lit 1)).put xs
  obtain ⟨saved,still⟩ := putAt (q:=bp w+225) (bytes:=1) (x:=.lit 1) space.toArea held.kept
    (by rw [space.adjacent,space.atOff 224];omega) (by rw [space.adjacent,space.atOff 224];omega)
  have iter : u.get 8 = .lit (bp w+160) := h.iter
  have ptr : t.get 20 = .ptr (addr (j+4)) := h.ptr
  refine ⟨⟨z,ys⟩,?_,⟨h.stack,rfl,rfl,saved⟩,keep.trans still⟩
  unfold tailCode
  rw [load 10 8 0 (.lit 0) h.iter (metaWord space.toArea held.slots 0 20 _),
    load (r:=a) 11 8 8 (.lit (addr size)) h.iter (metaWord space.toArea held.slots 8 21 _),
    loadByte (r:=b) 12 8 64 1 h.iter off flag,
    writeReg 13 (.xor 13 11 10) (.lit (addr size ^^^ 0)) (by intros;rfl),
    alu 13 (.sltu 0 13) (.lit neq) rfl,
    writeReg (r:=f) 12 (.or 12 12 13) (.lit 1) (by
      intros
      rw [Regs.core,show f.get 12 = .lit 1 from rfl,show f.get 13 = .lit neq from rfl,Value.binary]
      unfold neq
      split <;> rfl),
    writeReg 13 (.simple (.addi 13 0 1)) (.lit 1) (by intros;rfl)]
  rw [storeStep .sb 8 13 65 (.lit 1) space.snd (vaIter iter 65 225) rfl,
    writeReg 12 (.simple (.slli 12 12 63)) (.lit 0x8000000000000000) (by intros;rfl),
    writeReg (r:=t) 20 (.simple (.add 20 20 10)) (.ptr (addr (j+4))) (by
      intros
      rw [Regs.core,Regs.simple,ptr,show t.get 10 = .lit 0 from rfl,Value.add,
        show addr (j+4)+0 = addr (j+4) from BitVec.add_zero _]),
    alu 12 (.srai 12 63) (.lit (-1)) rfl,
    writeReg (r:=x) 11 (.simple (.sub 11 11 10)) (.lit (addr size)) (by
      intros
      rw [Regs.core,Regs.simple,show x.get 11 = .lit (addr size) from rfl,
        show x.get 10 = .lit 0 from rfl,Value.sub,show addr size-0 = addr size from BitVec.sub_zero _]),
    writeReg 10 (.simple (.and 10 12 20)) (.ptr (addr (j+4))) (by intros;rfl)]
  rfl

theorem plain (h : Located s r w j size none) (space : Space d w) :
    ∃ t, Family.step mask d (atMarker none) s = some (release,t) ∧
      Done t r w j size ∧ Still w s.cells t.cells := by
  obtain ⟨t,run,out,kept⟩ := tail (mask:=mask) h.toPatternByte space
  refine ⟨t,?_,out,kept⟩
  cases s with
  | mk u xs =>
    change Family.sites mask d (atMarker none) ⟨u,xs⟩ code = _
    unfold code
    rw [storeStep .sd 8 23 32 (.lit (addr size)) (space.word 24) (vaIter h.iter 32 192) h.right]
    exact run

end M0.Runtime.Reloc.Family.Queries.FindNext.Ordinary
