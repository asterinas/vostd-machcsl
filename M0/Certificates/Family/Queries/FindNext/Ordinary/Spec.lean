import M0.Certificates.Family.Queries.FindNext.Template
import M0.Certificates.Family.Queries.ByteScan.Link
import M0.Certificates.Family.Queries.SkipEnter.Validate.Link

/-! Rejection of a sibling with an ASCII node name. Only the call frame, the
query key and the short prologue up to the name scan depend on the lookup site. -/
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

def bp (w : Window) := w.stack+80
def high (w : Window) := bp w+232

/-- A lookup uses a 336-byte frame. Its saved registers occupy the last
104 bytes. The UTF-8 and split calls have 96-byte frames of their own. -/
structure Area (d : Data) (w : Window) : Prop where
  utf : SkipEnter.Validate.Buffer d (bp w) (bp w+160) (high w)
  spill : offset (SkipEnter.Validate.base (bp w)) + 96 = offset (bp w)
  word : ∀ i : Fin 27, Writable d (bp w + addr (i.val*8)) 8
  flag : Writable d (bp w+216) 1
  flags : Writable d (bp w+224) 2
  off : ∀ i : Fin 30, offset (bp w + addr (i.val*8)) = offset (bp w) + i.val * 8
  upper : ∀ i, offset (high w) ≤ offset (slot w.stack i)
  under : ∀ i, offset (slot w.stack i)+8 ≤ offset (w.cursor+0)
  before : offset (high w) ≤ offset (w.cursor+0)
  ordered : offset (w.cursor+0)+8 ≤ offset (w.cursor+8)
  ptr : Writable d (w.cursor+0) 8
  left : Writable d (w.cursor+8) 8

def Kept (w : Window) (xs ys : Cells) :=
  ∀ i v, Slot xs (slot w.stack i) v → Slot ys (slot w.stack i) v

structure Live (s : Model) (w : Window) (j : Nat) : Prop where
  stack : s.regs.get 2 = .lit (bp w)
  out : s.regs.get 8 = .lit w.out
  cur : s.regs.get 9 = .lit w.cursor
  device : s.regs.get 18 = .lit KA.deviceTree
  start : s.regs.get 21 = .ptr (addr j)

structure Slice (s : Model) (w : Window) (j len : Nat) : Prop extends Live s w j where
  total : s.regs.get 23 = .lit (addr len)
  pad : s.regs.get 25 = .lit 0
  len1 : s.regs.get 26 = .lit (addr (len-4))
  len2 : s.regs.get 27 = .lit (addr (len-4))
  saved : Slot s.cells (bp w+48) (.lit (addr len))

structure Start (s : Model) (w : Window) (j len : Nat) : Prop extends Slice s w j len where
  path : s.regs.get 10 = .lit w.key.path
  width : s.regs.get 11 = .lit w.key.width
  count : s.regs.get 12 = .lit 0
  name : s.regs.get 13 = .ptr (addr (j+4))
  iter : s.regs.get 14 = .ptr (addr (j+4))

structure Scanned (s : Model) (w : Window) (j len size : Nat) : Prop extends Slice s w j len where
  path : s.regs.get 10 = .lit w.key.path
  width : s.regs.get 11 = .lit w.key.width
  count : s.regs.get 12 = .lit (-addr size)
  name : s.regs.get 13 = .ptr (addr (j+4))

structure Saved (xs : Cells) (w : Window) : Prop where
  path : Slot xs (bp w+64) (.lit w.key.path)
  width : Slot xs (bp w+72) (.lit w.key.width)

structure Validated (s : Model) (w : Window) (j len size : Nat) : Prop extends Slice s w j len where
  key : Saved s.cells w
  ok : Slot s.cells (bp w+160) (.lit 0)
  ptr : Slot s.cells (bp w+168) (.ptr (addr (j+4)))
  count : Slot s.cells (bp w+176) (.lit (addr size))

end M0.Runtime.Reloc.Family.Queries.FindNext.Ordinary
