import M0.Certificates.Family.Queries.FindNext.Ordinary.Width

/-! Compute the pointer and remaining length after the aligned name,
while retaining the original cursor for a mismatching sibling. -/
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

def afterName (j size : Nat) := low size + addr j + 8
def rest (len size : Nat) := (addr len - addr (width size) - 0) + (-4)

structure Planned (s : Model) (w : Window) (j len size : Nat) : Prop extends Slice s w j len where
  key : Saved s.cells w
  ptr : Slot s.cells (bp w+168) (.ptr (addr (j+4)))
  count : Slot s.cells (bp w+56) (.lit (addr size))
  zero : s.regs.get 10 = .lit 0
  widthReg : s.regs.get 11 = .lit w.key.width
  pos : s.regs.get 13 = .ptr (afterName j size)
  aligned : s.regs.get 14 = .lit (addr (width size))

omit [Stack.Window] in
theorem notLt (room : n ≤ m) (small : m < 2^64) :
    bcond .BLTU (addr m) (addr n) = false := by
  simp only [bcond,BitVec.ult,addr,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt room small)]
  exact decide_eq_false (Nat.not_lt.mpr room)

private def planCode := rv_sites% KA.snapshot [rv_pc% KA.nodeFind [113],rv_pc% KA.nodeFind [118]]

theorem plan (h : Sized s w j len size)
    (room : width size ≤ len-4) (small : len < 2^64) :
    ∃ t, Family.step mask d (rv_pc% KA.nodeFind [113]) s = some (rv_pc% KA.nodeFind [118],t) ∧
      Planned t w j len size ∧ t.cells = s.cells := by
  cases s with
  | mk r xs =>
    let a := r.set 11 (.ptr (low size + addr j))
    let b := a.set 13 (.ptr (afterName j size))
    let c := b.set 11 (.lit w.key.width)
    let u := c.set 12 (.lit (addr (len-4)))
    have id : r.get 21 = .ptr (addr j) := h.start
    have lo : r.get 11 = .lit (low size) := h.low
    refine ⟨⟨u,xs⟩,?_,⟨⟨⟨h.stack,h.out,h.cur,h.device,h.start⟩,h.total,h.pad,
      h.len1,h.len2,h.saved⟩,h.key,h.ptr,h.count,h.zero,rfl,rfl,h.aligned⟩,rfl⟩
    change Family.sites mask d (rv_pc% KA.nodeFind [113]) ⟨r,xs⟩ planCode = _
    unfold planCode
    rw [writeReg 11 (.simple (.add 11 11 21)) (.ptr (low size + addr j)) (r:=r)
         (by intros;rw [Regs.core,Regs.simple,lo,id];rfl),
      writeReg 13 (.simple (.addi 13 11 8)) (.ptr (afterName j size)) (by intros;rfl),
      load 11 2 72 (.lit w.key.width) (r:=b) h.stack h.key.width.load,
      move 12 27 (.lit (addr (len-4))) (r:=c) h.len2,
      branch (r:=u) .BLTU 27 14 6 _ _ (rv_pc% KA.nodeFind [119]) (rv_pc% KA.nodeFind [118])
        h.len2 h.aligned,notLt room (by omega)]
    rfl

end M0.Runtime.Reloc.Family.Queries.FindNext.Ordinary
