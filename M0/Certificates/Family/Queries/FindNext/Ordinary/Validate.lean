import M0.Certificates.Family.Queries.FindNext.Ordinary.Scan
import M0.Certificates.Family.Queries.FindNext.Ordinary.Memory

/-! The linked call to core::str::from_utf8 takes the exact slice found by
the child C-string loop, saving the search key across the call. -/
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

def returned := rv_pc% KA.nodeFind [104]
def stash (w : Window) (xs : Cells) :=
  (Cell.mk (offset (bp w+64)) 8 (.lit w.key.path)).put
    ((Cell.mk (offset (bp w+72)) 8 (.lit w.key.width)).put xs)

private def code := rv_sites% KA.snapshot [rv_pc% KA.nodeFind [97],returned]

private theorem call (h : Scanned s w j len size) (area : Area d w) :
    ∃ t, Family.step mask d (rv_pc% KA.nodeFind [97]) s = some (KA.fromUtf8,t) ∧
      SkipEnter.Validate.Args t (bp w) (bp w+160) returned (j+4) size ∧
      Live t w j ∧ t.regs.get 23 = .lit (addr len) ∧ t.regs.get 25 = .lit 0 ∧
      t.regs.get 26 = .lit (addr (len-4)) ∧ t.regs.get 27 = .lit (addr (len-4)) ∧
      t.cells = stash w s.cells := by
  cases s with
  | mk r xs =>
    let a := r.set 12 (.lit (addr size))
    let b := a.set 10 (.lit (bp w+160))
    let u := ((b.set 11 (.ptr (addr (j+4)))).set 1 (.lit ((rv_pc% KA.nodeFind [102])+0x3000))).set 1
      (.lit returned)
    have stack : r.get 2 = .lit (bp w) := h.stack
    have count : r.get 12 = .lit (-addr size) := h.count
    refine ⟨⟨u,stash w xs⟩,?_,⟨rfl,h.stack,rfl,rfl,rfl⟩,
      ⟨h.stack,h.out,h.cur,h.device,h.start⟩,h.total,h.pad,h.len1,h.len2,rfl⟩
    change Family.sites mask d (rv_pc% KA.nodeFind [97]) ⟨r,xs⟩ code = _
    unfold code
    rw [storeStep .sd 2 11 72 (.lit w.key.width) (area.word 9) (va (k:=72) stack) h.width,
      storeStep .sd 2 10 64 (.lit w.key.path) (area.word 8) (va (k:=64) stack) h.path,
      assign (.simple (.sub 12 0 12)) 12 (.lit (addr size)) (r:=r) (by
        simp only [Regs.core,Regs.simple,count,show r.get 0 = .lit 0 from rfl,Value.sub,
          show (0:PAddr) - -addr size = addr size from (BitVec.zero_sub _).trans BitVec.neg_neg]),
      assign (.simple (.addi 10 2 160)) 10 (.lit (bp w+160)) (r:=a) (by
        simp only [Regs.core,Regs.simple,va (k:=160) (show a.get 2 = .lit (bp w) from stack)]
        rfl),
      move (r:=b) 11 13 (.ptr (addr (j+4))) h.name]
    rfl

theorem validate (h : Scanned s w j len size) (area : Area d w)
    (text : SkipEnter.Validate.Text mask d (j+4) size) :
    ∃ n t, Family.run mask d (rv_pc% KA.nodeFind [97]) s n = some (returned,t) ∧
      Validated t w j len size ∧ Kept w s.cells t.cells := by
  obtain ⟨u,step,args,live,total,pad,l1,l2,cells⟩ := call (mask:=mask) h area
  obtain ⟨n,t,path,ok⟩ := SkipEnter.Validate.check args area.utf text
  have between (p v) (a : offset (bp w) ≤ offset p) (b : offset p+8 ≤ offset (bp w)+160)
      (slot : Slot (stash w s.cells) p v) : Slot t.cells p v :=
    ok.between _ _ (by rw [area.spill];exact a) (by rw [area.atOff 160];exact b) (by rw [cells];exact slot)
  have lenAt : Slot t.cells (bp w+48) (.lit (addr len)) := by
    refine between _ _ (by rw [area.atOff 48];omega) (by rw [area.atOff 48];omega) ?_
    exact apart (apart h.saved (.inr (by rw [area.atOff 48,area.atOff 72];omega)))
      (.inr (by rw [area.atOff 48,area.atOff 64];omega))
  have saved : Saved t.cells w := by
    refine ⟨between _ _ (by rw [area.atOff 64];omega) (by rw [area.atOff 64];omega) (writeWord (area.word 8)),
      between _ _ (by rw [area.atOff 72];omega) (by rw [area.atOff 72];omega) ?_⟩
    exact apart (writeWord (area.word 9)) (.inl (by rw [area.atOff 64,area.atOff 72]))
  refine ⟨n+1,t,?_,⟨⟨⟨ok.stack,ok.s0.trans live.out,ok.s1.trans live.cur,
    ok.s2.trans live.device,ok.s5.trans live.start⟩,ok.s7.trans total,ok.s9.trans pad,
    ok.s10.trans l1,ok.s11.trans l2,lenAt⟩,saved,ok.tag,?_,?_⟩,?_⟩
  · rw [Family.run,step,Option.bind_some]
    exact path
  · have p := ok.ptr
    rw [BitVec.add_assoc,show (160:PAddr)+8 = 168 by decide] at p
    exact p
  · have p := ok.sizeSlot
    rw [BitVec.add_assoc,show (160:PAddr)+16 = 176 by decide] at p
    exact p
  intro i v hv
  apply ok.above _ _ (area.upper i)
  rw [cells]
  have kept : Kept w s.cells (stash w s.cells) :=
    ((Kept.refl _ _).push area (by rw [area.atOff 72,area.high];omega)).push area
      (by rw [area.atOff 64,area.high];omega)
  exact kept i v hv

end M0.Runtime.Reloc.Family.Queries.FindNext.Ordinary
