import M0.Certificates.Family.Queries.SkipTail.Link

/-! Normal return from the linked skip_current_node, including all five save slots. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipReturn
open MachCSL M0.Early M0.Bare M0.Mapped SkipTail
set_option maxHeartbeats 4800000
set_option maxRecDepth 65536

variable [Stack.Window] {mask : Mask} {d : Data} {dt : File}
  {s : Model} {r : Regs} {cs : Cells} {p n sp cur : PAddr} {j len k stop limit : Nat}

def resume := rv_pc% KA.skipNode [127]

structure EndInput (s : Model) (sp cur : PAddr) (j len : Nat) : Prop where
  stack : s.regs.get 2 = .lit sp
  cursor : s.regs.get 8 = .lit cur
  left : s.regs.get 10 = .lit (addr len)
  ptr : s.regs.get 11 = .ptr (addr j)
  token : s.regs.get 13 = .lit 0x02000000

/-- The return address and live callee-saved registers can belong either
to an outer skip_current_node call or to any other caller. -/
structure Caller where
  ra : PAddr
  s0 : Value
  s1 : Value
  s2 : Value
  s3 : Value

def parent (cur : PAddr) (caller : Value) : Caller :=
  ⟨resume,.lit cur,caller,.lit 0x01000000,.lit 3⟩

structure Slot (cs : Cells) (a : PAddr) (v : Value) : Prop where
  legalAt : legal a 8 Stack.localBank = true
  stack : inStack a 8 = true
  known : lookup (offset a) 8 cs = some v

structure Saved (cs : Cells) (sp : PAddr) (c : Caller) : Prop where
  ra : Slot cs (sp+72) (.lit c.ra)
  s0 : Slot cs (sp+64) c.s0
  s1 : Slot cs (sp+56) c.s1
  s2 : Slot cs (sp+48) c.s2
  s3 : Slot cs (sp+40) c.s3

/-- Byte separation between the three writes and every live save slot. -/
def Clear (sp cur a : PAddr) : Prop :=
  Cell.disjoint ⟨offset (sp+8),4,.lit 0⟩ ⟨offset a,8,.lit 0⟩ = true ∧
  Cell.disjoint ⟨offset (cur+0),8,.lit 0⟩ ⟨offset a,8,.lit 0⟩ = true ∧
  Cell.disjoint ⟨offset (cur+8),8,.lit 0⟩ ⟨offset a,8,.lit 0⟩ = true

structure Layout (sp cur : PAddr) : Prop where
  ra : Clear sp cur (sp+72)
  s0 : Clear sp cur (sp+64)
  s1 : Clear sp cur (sp+56)
  s2 : Clear sp cur (sp+48)
  s3 : Clear sp cur (sp+40)
  cursor : offset (cur+0)+8 ≤ offset (cur+8)
  tag : offset (sp+8)+4 ≤ offset (cur+0)

structure Restored (s : Model) (sp : PAddr) (c : Caller) : Prop where
  ra : s.regs.get 1 = .lit c.ra
  stack : s.regs.get 2 = .lit (sp+80)
  s0 : s.regs.get 8 = c.s0
  s1 : s.regs.get 9 = c.s1
  s2 : s.regs.get 18 = c.s2
  s3 : s.regs.get 19 = c.s3

structure Output (s : Model) (sp cur : PAddr) (c : Caller) (j len : Nat) : Prop extends
    Restored s sp c where
  ptr : Slot s.cells (cur+0) (.ptr (addr j))
  left : Slot s.cells (cur+8) (.lit (addr len))

end M0.Runtime.Reloc.Family.Queries.SkipReturn
