import M0.Certificates.Family.Queries.SkipEnter.Proof
import M0.DeviceTree.Ascii.Setup
import M0.Certificates.Family.Queries.SkipReturn.NameSpec

/-! ASCII name validation in the relocatable interpreter. The UTF-8
callee saves twelve registers and writes its three output words above
the spill area. All still-live frames are above these writes. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipEnter.Validate
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr Writable storeStep)
open SkipReturn (Slot)

set_option maxHeartbeats 6000000
set_option maxRecDepth 65536

variable [Stack.Window] {mask : Mask} {d : Data} {s t : Model} {r : Regs} {cs : Cells}
  {sp cur p n a : PAddr} {caller v : Value} {j len size i : Nat}

def base (sp : PAddr) := sp+(-96)

structure Buffer (d : Data) (sp dst high : PAddr) : Prop where
  spill : ∀ k : Fin 12, Writable d (base sp + addr (8*k.val)) 8
  off : ∀ k : Fin 12, offset (base sp + addr (8*k.val)) = offset (base sp)+8*k.val
  tag : Writable d (dst+0) 8
  ptr : Writable d (dst+8) 8
  size : Writable d (dst+16) 8
  before : offset (base sp)+96 ≤ offset dst
  ordered : offset dst+8 ≤ offset (dst+8)
  tail : offset (dst+8)+8 ≤ offset (dst+16)
  clear : offset (dst+16)+8 ≤ offset high

structure Args (s : Model) (sp dst ra : PAddr) (j size : Nat) : Prop where
  returnAt : s.regs.get 1 = .lit ra
  stack : s.regs.get 2 = .lit sp
  result : s.regs.get 10 = .lit dst
  text : s.regs.get 11 = .ptr (addr j)
  count : s.regs.get 12 = .lit (addr size)

structure Success (s t : Model) (sp dst high : PAddr) (j size : Nat) : Prop where
  stack : t.regs.get 2 = .lit sp
  s0 : t.regs.get 8 = s.regs.get 8
  s1 : t.regs.get 9 = s.regs.get 9
  s2 : t.regs.get 18 = s.regs.get 18
  s3 : t.regs.get 19 = s.regs.get 19
  s4 : t.regs.get 20 = s.regs.get 20
  s5 : t.regs.get 21 = s.regs.get 21
  s6 : t.regs.get 22 = s.regs.get 22
  s7 : t.regs.get 23 = s.regs.get 23
  s8 : t.regs.get 24 = s.regs.get 24
  s9 : t.regs.get 25 = s.regs.get 25
  s10 : t.regs.get 26 = s.regs.get 26
  s11 : t.regs.get 27 = s.regs.get 27
  tag : Slot t.cells dst (.lit 0)
  ptr : Slot t.cells (dst+8) (.ptr (addr j))
  sizeSlot : Slot t.cells (dst+16) (.lit (addr size))
  between : ∀ a v, offset (base sp)+96 ≤ offset a → offset a+8 ≤ offset dst →
    Slot s.cells a v → Slot t.cells a v
  above : ∀ a v, offset high ≤ offset a → Slot s.cells a v → Slot t.cells a v

structure Area (d : Data) (sp : PAddr) : Prop where
  spill : ∀ k : Fin 12, Writable d (base sp + addr (8*k.val)) 8
  off : ∀ k : Fin 12, offset (base sp + addr (8*k.val)) = offset (base sp)+8*k.val
  tag : Writable d ((sp+8)+0) 8
  ptr : Writable d ((sp+8)+8) 8
  size : Writable d ((sp+8)+16) 8
  before : offset (base sp)+96 ≤ offset (sp+8)
  ordered : offset (sp+8)+8 ≤ offset (sp+16)
  tail : offset (sp+16)+8 ≤ offset (sp+24)
  clear : offset (sp+24)+8 ≤ offset (sp+40)

def Above (xs ys : Cells) (sp : PAddr) :=
  ∀ a v, offset (sp+40) ≤ offset a → Slot xs a v → Slot ys a v

structure Text (mask : Mask) (d : Data) (j size : Nat) : Prop where
  inside : j+size ≤ d.size
  small : d.size < 2^64
  ascii : ∀ i, i < size → (d.text (j + i)).toNat < 128
  span : mask.outside j size
  words : 16 ≤ size → Early.read d.ro (roOffset FdtKeys.mask) 8 = Ascii.mask

omit [Stack.Window] in
theorem Text.free (h : Text mask d j size) (i : Nat) (hi : i < size) :
    mask.outside (j + i) 1 := Mask.sub h.span hi

structure Live (r : Regs) (sp dst ra : PAddr) (j size : Nat) : Prop where
  ra : r.get 1 = .lit ra
  stack : r.get 2 = .lit (base sp)
  out : r.get 10 = .lit dst
  ptr : r.get 11 = .ptr (addr j)
  len : r.get 12 = .lit (addr size)

structure Cursor (r : Regs) (sp dst ra : PAddr) (j size i : Nat) : Prop extends Live r sp dst ra j size where
  pos : r.get 13 = .lit (addr i)
  start : r.get 14 = .lit (Ascii.delta (addr j))
  stop : r.get 15 = .lit (addr (size-15))
  last : r.get 16 = .lit (-addr size)

def reg (k : Fin 12) := BitVec.ofNat 5 (if k.val < 10 then 27-k.val else 19-k.val)
def entry (sp : PAddr) (r : Regs) (k : Fin 12) :=
  Cell.mk (offset (base sp + addr (8*k.val))) 8 (r.get (reg k))

def spill (cs : Cells) (sp : PAddr) (r : Regs) : Cells :=
  ((List.finRange 12).foldr (fun k xs => (entry sp r k).put xs) cs)

def filled (cs : Cells) (dst : PAddr) (j size : Nat) :=
  (Cell.mk (offset dst) 8 (.lit 0)).put
    ((Cell.mk (offset (dst+16)) 8 (.lit (addr size))).put
      ((Cell.mk (offset (dst+8)) 8 (.ptr (addr j))).put cs))

structure Stored (cs : Cells) (sp : PAddr) (r : Regs) : Prop where
  slot : ∀ k : Fin 12, Slot cs (base sp + addr (8*k.val)) (r.get (reg k))

end M0.Runtime.Reloc.Family.Queries.SkipEnter.Validate
