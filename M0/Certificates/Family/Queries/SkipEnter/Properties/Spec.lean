import M0.Certificates.Family.Queries.SkipEnter.Memory
import M0.Certificates.Family.Queries.SkipReturn.NameSpec

/-! The property iterator only needs the new cursor and the caller's
saved registers. No assumptions on the property's payload. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipEnter.Properties
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (Source Word BytesAt Writable addr add4 cancel4 storeStep)

set_option maxHeartbeats 4400000
set_option maxRecDepth 65536

variable [Stack.Window] {mask : Mask} {d : Data} {dt : File}
  {s : Model} {r : Regs} {cs : Cells} {sp cur p n : PAddr} {caller : Value} {j len k limit stop : Nat}

def call := rv_pc% KA.skipNode [90]
def resume := rv_pc% KA.skipNode [95]
def check := rv_pc% KA.skipNode [97]

structure Live (s : Model) (sp cur : PAddr) (caller : Value) : Prop
    extends Parent s sp cur caller where
  prop : s.regs.get 18 = .lit 0x03000000
  bound : s.regs.get 19 = .lit 3

structure Input (s : Model) (sp cur : PAddr) (caller : Value) : Prop
    extends Live s sp cur caller where
  ret : s.regs.get 1 = .lit resume
  dst : s.regs.get 10 = .lit (sp+8)
  cursorArg : s.regs.get 11 = .lit cur
  callerArg : s.regs.get 12 = caller

def Protected (xs ys : Cells) (sp cur : PAddr) : Prop :=
  ∀ a v, offset (sp+40) ≤ offset a → SkipReturn.Clear sp cur a →
    SkipReturn.Slot xs a v → SkipReturn.Slot ys a v

def Parse (mask : Mask) (d : Data) (sp cur : PAddr) (caller : Value)
    (limit j k : Nat) : Prop :=
  ∀ {s : Model}, Input s sp cur caller → Position s.cells cur j (limit-j) →
    ∃ n t, Family.run mask d KA.nodeProperty s n = some (resume,t) ∧
      Live t sp cur caller ∧ Position t.cells cur k (limit-k) ∧
      High s.regs t.regs ∧ Protected s.cells t.cells sp cur

end M0.Runtime.Reloc.Family.Queries.SkipEnter.Properties
