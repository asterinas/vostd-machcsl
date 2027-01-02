import M0.Certificates.Family.Queries.SkipFeature.Walk.Space

/-! NodeProperty::as_str passes the property value to from_utf8, then
removes every trailing NUL. Its caller may choose the result register
context, return PC, stack base, property slot and payload. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipFeature.PropertyText
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr Source Word Writable)
open SkipReturn (Slot)
open SkipEnter.Validate (Args Success Text)

set_option maxHeartbeats 5600000
set_option maxRecDepth 65536

def validated := rv_pc% KA.nodeString [7]
def exitPC := rv_pc% KA.nodeString [10]
def setup := rv_pc% KA.nodeString [13]
def dropPC := rv_pc% KA.nodeString [17]
def loopPC := rv_pc% KA.nodeString [20]
def readPC := rv_pc% KA.nodeString [21]
def emptyPC := rv_pc% KA.nodeString [59]

structure Frame where
  top : Nat
  prop : PAddr
  ret : PAddr

def Frame.sp (f : Frame) := Stack.addr f.top
def Frame.base (f : Frame) := f.sp+(-32)
def Frame.region (f : Frame) : Region := ⟨f.top,0,0⟩

def trim (text : Bytes) (j : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => if text (j + i) = 0 then trim text j i else i+1

structure Input (f : Frame) (s : Model) (j len : Nat) : Prop where
  stack : s.regs.get 2 = .lit f.sp
  ret : s.regs.get 1 = .lit f.ret
  arg : s.regs.get 10 = .lit f.prop
  ptr : Slot s.cells (f.prop+16) (.ptr (addr j))
  size : Slot s.cells (f.prop+24) (.lit (addr len))

structure Space (f : Frame) (d : Data) : Prop where
  ra : Writable d (f.base+24) 8
  area : SkipEnter.Validate.Buffer d f.base f.base (f.base+24)
  below : offset (f.base+24)+8 ≤ f.top
  start : f.top ≤ offset (f.prop+16)
  finish : f.top ≤ offset (f.prop+24)

structure Holds (orig r : Regs) : Prop where
  s0 : r.get 8 = orig.get 8
  s1 : r.get 9 = orig.get 9
  s2 : r.get 18 = orig.get 18
  s3 : r.get 19 = orig.get 19
  high : High orig r

structure Live (f : Frame) (orig : Regs) (s : Model) : Prop extends Holds orig s.regs where
  sp : s.regs.get 2 = .lit f.base
  saved : Slot s.cells (f.base+24) (.lit f.ret)

structure Loop (f : Frame) (orig : Regs) (s : Model) (j len : Nat) : Prop extends Live f orig s where
  ptr : s.regs.get 10 = .ptr (addr j)
  len : s.regs.get 14 = .lit (addr len)

structure Output (f : Frame) (orig : Regs) (t : Model) (j len : Nat) : Prop extends Holds orig t.regs where
  sp : t.regs.get 2 = .lit f.sp
  ra : t.regs.get 1 = .lit f.ret
  ptr : t.regs.get 10 = .ptr (addr j)
  len : t.regs.get 11 = .lit (addr len)

end M0.Runtime.Reloc.Family.Queries.SkipFeature.PropertyText
