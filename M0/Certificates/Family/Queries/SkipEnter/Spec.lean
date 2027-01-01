import M0.Certificates.Family.Queries.SkipTail.Child
import M0.Certificates.Family.Queries.ByteScan.Proof

/-! Contract for the initial child test and recursive call in
skip_current_node. Both the shared parser cursor and its stack location
are parameters, as are the stack pointer and the second argument. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipEnter
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (Source Word BytesAt Writable addr add4 cancel4 storeStep)

set_option maxHeartbeats 4400000
set_option maxRecDepth 65536

variable [Stack.Window] {mask : Mask} {d : Data} {dt : File}
  {s : Model} {r : Regs} {cs : Cells} {sp cur p n : PAddr} {caller : Value} {j len : Nat}

def inspect := rv_pc% KA.skipNode [109]
def first := rv_pc% KA.skipNode [122]
def again := rv_pc% KA.skipNode [123]
def resume := rv_pc% KA.skipNode [127]
def readTag := rv_pc% KA.skipNode [10]
def beforeName := rv_pc% KA.skipNode [35]
def setup := rv_pc% KA.skipNode [37]

structure Parent (s : Model) (sp cur : PAddr) (caller : Value) : Prop where
  stack : s.regs.get 2 = .lit sp
  cursor : s.regs.get 8 = .lit cur
  arg : s.regs.get 9 = caller

structure Ready (s : Model) (sp cur : PAddr) (caller : Value) : Prop extends Parent s sp cur caller where
  child : s.regs.get 18 = .lit 0x01000000
  bound : s.regs.get 19 = .lit 3

structure Entry (s : Model) (sp cur : PAddr) (caller : Value) : Prop where
  stack : s.regs.get 2 = .lit sp
  cursor : s.regs.get 10 = .lit cur
  arg : s.regs.get 11 = caller

structure Call (s t : Model) (sp cur : PAddr) (caller : Value) : Prop extends Entry t sp cur caller where
  saved : Ready t sp cur caller
  ret : t.regs.get 1 = .lit resume
  cells : t.cells = s.cells
  high : High s.regs t.regs

structure Stream (d : Data) (cs : Cells) (cur : PAddr) (j len : Nat) : Prop where
  ptr : fetch d cs .ld (.lit (cur+0)) = some (.ptr (addr j))
  left : fetch d cs .ld (.lit (cur+8)) = some (.lit (addr len))

/-- The five callee-saved registers and the decoded tag. -/
structure Frame (d : Data) (sp : PAddr) : Prop where
  ra : Writable d (sp+72) 8
  s0 : Writable d (sp+64) 8
  s1 : Writable d (sp+56) 8
  s2 : Writable d (sp+48) 8
  s3 : Writable d (sp+40) 8
  tag : Writable d (sp+8) 4

def saved (cs : Cells) (sp : PAddr) (r : Regs) : Cells :=
  let push := fun (k : PAddr) (i : BitVec 5) => Cell.mk (offset (sp+k)) 8 (r.get i)
  (push 40 19).put ((push 48 18).put ((push 56 9).put ((push 64 8).put ((push 72 1).put cs))))

def tagged (cs : Cells) (sp : PAddr) :=
  (Cell.mk (offset (sp+8)) 4 (.lit 1)).put cs

end M0.Runtime.Reloc.Family.Queries.SkipEnter
