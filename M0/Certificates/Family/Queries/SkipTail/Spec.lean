import M0.Certificates.Family.Queries.NopRun
import M0.DeviceTree.Arguments.Diagnostic

/-! The child loop has read a token other than BEGIN_NODE, so the linked
skip_current_node can only consume padding and check for END_NODE. A child
after padding is handled as a distinct outcome of this same instruction path. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipTail
open MachCSL M0.Early M0.Bare M0.Mapped
set_option maxHeartbeats 3200000
set_option maxRecDepth 32768

variable [Stack.Window] {mask : Mask} {d : Data} {dt : File}
  {s : Model} {r : Regs} {cs : Cells} {p n sp cur : PAddr} {j len k : Nat}

def afterChild := rv_pc% KA.skipNode [129]
def check := rv_pc% KA.skipNode [141]
def first := rv_pc% KA.skipNode [143]
def again := rv_pc% KA.skipNode [145]
def scan := rv_pc% KA.skipNode [146]
def save := rv_pc% KA.skipNode [159]
def close := rv_pc% KA.skipNode [162]
def restore := rv_pc% KA.skipNode [189]

inductive Next where
  | child | endNode
  deriving DecidableEq

def Next.tag : Next → Nat
  | .child => 1
  | .endNode => 2

def Next.pc : Next → PAddr
  | .child => Diagnostic.sibling
  | .endNode => restore

def Next.raw : Next → PAddr
  | .child => 0x01000000
  | .endNode => 0x02000000

def addr (j : Nat) := BitVec.ofNat 64 j

structure Source (d : Data) (dt : File) : Prop where
  text : d.text = Dtb.byte dt
  size : d.size = dt.size
  small : dt.size < 2^64

/-- No other part of the file is inspected from this branch. -/
structure Word (dt : File) (mask : Mask) (j t : Nat) : Prop where
  inside : j+4 ≤ dt.size
  value : Fdt.word dt j = t
  free : ∀ i : Fin 4, mask.outside (j + i.val) 1

/-- A structurally valid tail for the current call, or the prefix of
a sibling that the reader encounters after it leaves the child loop. -/
inductive Tail (dt : File) (mask : Mask) : Nat → Nat → Next → Prop where
  | last {j : Nat} {kind : Next} : Word dt mask j kind.tag → Tail dt mask j j kind
  | pad {j stop : Nat} {kind : Next} : Word dt mask j 4 → Tail dt mask (j+4) stop kind →
      Tail dt mask j stop kind

def Writable (d : Data) (a : PAddr) (w : Nat) :=
  legal a w Stack.localBank = true ∧ inStack a w = true ∧
    (List.range w).all (fun j => d.writable (offset a+j)) = true

structure Frame (d : Data) (sp cur : PAddr) : Prop where
  pointer : Writable d (cur+0) 8
  length : Writable d (cur+8) 8
  tag : Writable d (sp+8) 4

structure Input (s : Model) (sp cur : PAddr) (j len : Nat) : Prop where
  stack : s.regs.get 2 = .lit sp
  cursor : s.regs.get 8 = .lit cur
  left : s.regs.get 10 = .lit (addr len)
  ptr : s.regs.get 11 = .ptr (addr j)
  nop : s.regs.get 13 = .lit Nop.mark

def saved (cs : Cells) (cur p n : PAddr) : Cells :=
  (Cell.mk (offset (cur+8)) 8 (.lit n)).put ((Cell.mk (offset (cur+0)) 8 (.ptr p)).put cs)

structure Result (s : Model) (sp cur : PAddr) (stop left : Nat) (kind : Next) : Prop where
  stack : s.regs.get 2 = .lit sp
  cursor : s.regs.get 8 = .lit cur
  length : s.regs.get 10 = .lit (addr left)
  ptr : s.regs.get 11 = .ptr (addr (stop+4))
  actual : s.regs.get 12 = .lit (addr kind.tag)
  expected : s.regs.get 13 = .lit 0x02000000
  raw : s.regs.get 14 = .lit kind.raw

end M0.Runtime.Reloc.Family.Queries.SkipTail
