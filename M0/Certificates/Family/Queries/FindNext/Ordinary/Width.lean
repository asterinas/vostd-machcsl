import M0.Certificates.Family.Queries.FindNext.Ordinary.Validate

/-! Test the Rust Result and establish the padded name width.
The saved cursor length includes the four-byte BEGIN_NODE token. -/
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

open SkipEnter.Validate (branch)

def width (size : Nat) := Fdt.align4 (size+1)
def low (size : Nat) := addr size &&& (-4)

private def okCode := rv_sites% KA.snapshot [returned,rv_pc% KA.nodeFind [106]]
private def sizeCode := rv_sites% KA.snapshot [rv_pc% KA.nodeFind [106],rv_pc% KA.nodeFind [111]]

structure Sized (s : Model) (w : Window) (j len size : Nat) : Prop extends Slice s w j len where
  key : Saved s.cells w
  ptr : Slot s.cells (bp w+168) (.ptr (addr (j+4)))
  count : Slot s.cells (bp w+56) (.lit (addr size))
  zero : s.regs.get 10 = .lit 0
  low : s.regs.get 11 = .lit (Ordinary.low size)
  aligned : s.regs.get 14 = .lit (addr (width size))

omit [Stack.Window] in
theorem lessEq (room : n ≤ m) (small : m < 2^64) :
    bcond .BGEU (addr m) (addr n) = true := by
  simp only [bcond,Bool.not_eq_true',BitVec.ult,addr,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt room small)]
  exact decide_eq_false (Nat.not_lt.mpr room)

private theorem passed (h : Validated s w j len size) :
    Family.step mask d returned s = some (rv_pc% KA.nodeFind [106],⟨s.regs.set 10 (.lit 0),s.cells⟩) := by
  cases s with
  | mk r xs =>
    change Family.sites mask d returned ⟨r,xs⟩ okCode = _
    unfold okCode
    rw [load 10 2 160 (.lit 0) h.stack h.ok.load]
    rfl

private def updated (r : Regs) (size : Nat) :=
  let a := (r.set 10 (.lit 0)).set 11 (.lit (addr size))
  (a.set 11 (.lit (low size))).set 14 (.lit (addr (width size)))

private theorem sized (h : Validated s w j len size) (area : Area d w)
    (room : width size ≤ len-4) (small : len < 2^64) :
    Family.step mask d (rv_pc% KA.nodeFind [106]) ⟨s.regs.set 10 (.lit 0),s.cells⟩ =
      some (rv_pc% KA.nodeFind [113],⟨updated s.regs size,
        (Cell.mk (offset (bp w+56)) 8 (.lit (addr size))).put s.cells⟩) := by
  have enough := lessEq room (by omega)
  have sz : size < 2^64 := by unfold width Fdt.align4 at room;omega
  let r := s.regs.set 10 (.lit 0)
  let t := r.set 11 (.lit (addr size))
  let u := t.set 11 (.lit (low size))
  let v := u.set 14 (.lit (addr (width size)))
  have base : t.get 2 = .lit (bp w) := h.stack
  change Family.sites mask d (rv_pc% KA.nodeFind [106]) ⟨r,s.cells⟩ sizeCode = _
  unfold sizeCode
  rw [load (r:=r) 11 2 176 (.lit (addr size)) h.stack h.count.load,
      storeStep .sd 2 11 56 (.lit (addr size)) (area.word 7) (va (k:=56) base) rfl,
      assign (.andi 11 11 0xffc) 11 (.lit (low size)) rfl,
      assign (.simple (.addi 14 11 4)) 14 (.lit (addr (width size))) (r:=u) (by
        rw [show addr (width size) = low size + 4 from (SkipReturn.nameWidth sz).symm]
        rfl),
      branch .BGEU 26 14 8 _ _ (rv_pc% KA.nodeFind [113]) (rv_pc% KA.nodeFind [111])
        (r:=v) h.len1 (show v.get 14 = .lit (addr (width size)) from rfl),
      ite_eq_left enough]
  rfl

theorem sizeName (h : Validated s w j len size) (area : Area d w)
    (room : width size ≤ len-4) (small : len < 2^64) :
    ∃ t, Family.run mask d returned s 2 = some (rv_pc% KA.nodeFind [113],t) ∧
      Sized t w j len size ∧ Kept w s.cells t.cells := by
  let xs := (Cell.mk (offset (bp w+56)) 8 (.lit (addr size))).put s.cells
  have keep : Retains w 64 s.cells xs := (Retains.refl _ _ _).below (by rw [area.atOff 56])
  have lenAt : Slot xs (bp w+48) (.lit (addr len)) :=
    apart h.saved (.inr (by rw [area.atOff 48,area.atOff 56]))
  refine ⟨⟨updated s.regs size,xs⟩,?_,⟨⟨⟨h.stack,h.out,h.cur,h.device,h.start⟩,h.total,h.pad,
    h.len1,h.len2,lenAt⟩,⟨keep.atSlot area 64 h.key.path,keep.atSlot area 72 h.key.width⟩,
    keep.atSlot area 168 h.ptr,writeWord (area.word 7),rfl,rfl,rfl⟩,keep.kept area⟩
  rw [Family.run,passed h,Option.bind_some,Family.run,sized h area room small,
    Option.bind_some,Family.run]

end M0.Runtime.Reloc.Family.Queries.FindNext.Ordinary
