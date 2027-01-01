import M0.Certificates.Family.Queries.SkipTail.Store
import M0.Certificates.Family.Queries.SkipTail.Loop

/-! At the test for another child, find_node treats padding as the end
of the entire list. A BEGIN_NODE after padding reaches a null result.
The structure block limit is exclusive. The control path into the next
child starts at the same PC with a BEGIN_NODE in place of the first NOP. -/
namespace M0.Runtime.Reloc.Family.Queries.FindTail
open MachCSL M0.Early M0.Bare M0.Mapped
open SkipTail (Source Word Tail BytesAt Writable saved storeStep addr add4 cancel4)

set_option maxHeartbeats 3200000
set_option maxRecDepth 65536

variable [Stack.Window] {mask : Mask} {d : Data} {dt : File}
  {s : Model} {r : Regs} {cs : Cells} {p n out cur : PAddr} {j limit stop : Nat}

def inspect := rv_pc% KA.nodeFind [334]
def descend := rv_pc% KA.nodeFind [346]
def check := rv_pc% KA.nodeFind [358]
def first := rv_pc% KA.nodeFind [360]
def save := rv_pc% KA.nodeFind [376]
def decrement := rv_pc% KA.nodeFind [379]
def setPtr := rv_pc% KA.nodeFind [383]
def setLen := rv_pc% KA.nodeFind [95]
def miss := rv_pc% KA.nodeFind [236]
def restore := rv_pc% KA.nodeFind [237]

structure Frame (d : Data) (cur out : PAddr) : Prop where
  pointer : Writable d (cur+0) 8
  length : Writable d (cur+8) 8
  result : Writable d (out+0) 8

structure Input (d : Data) (s : Model) (cur out : PAddr) (j len : Nat) : Prop where
  ptr : s.regs.get 9 = .lit cur
  result : s.regs.get 8 = .lit out
  length : s.regs.get 10 = .lit (addr len)
  test : s.regs.get 21 = .lit 0x01000000
  pos : fetch d s.cells .ld (.lit (cur+0)) = some (.ptr (addr j))

def before (cs : Cells) (cur : PAddr) (stop limit : Nat) (padded : Bool) : Cells :=
  if padded then saved cs cur (addr stop) (addr (limit-stop)) else cs

def written (cs : Cells) (cur out : PAddr) (stop limit : Nat) (padded : Bool := true) : Cells :=
  let before := before cs cur stop limit padded
  let after := saved before cur (addr (stop+4)) (addr (limit-(stop+4)))
  (Cell.mk (offset (out+0)) 8 (.lit 0)).put after

structure Result (s t : Model) (cur out : PAddr) (stop limit : Nat)
    (kind : SkipTail.Next := .child) (padded : Bool := true) : Prop where
  ptr : t.regs.get 9 = .lit cur
  result : t.regs.get 8 = .lit out
  left : t.regs.get 10 = .lit (addr (limit-(stop+4)))
  pos : t.regs.get 11 = .ptr (addr (stop+4))
  raw : t.regs.get 14 = .lit kind.raw
  cells : t.cells = written s.cells cur out stop limit padded
  stack : t.regs.get 2 = s.regs.get 2

theorem Result.child {t : Model} (h : Result s t cur out stop limit) :
    t.regs.get 14 = .lit 0x01000000 := h.raw

end M0.Runtime.Reloc.Family.Queries.FindTail
