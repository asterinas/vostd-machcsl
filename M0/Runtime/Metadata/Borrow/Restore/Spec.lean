import M0.Runtime.Metadata.Borrow.Restore.Code
import M0.Runtime.Metadata.Borrow.Finish.Spec
import M0.Runtime.Metadata.Borrow.Segment.Contract

/-! The return value and the saved caller registers are independent of
the table contents. Loads follow the same save list as the prologue. -/
namespace M0.Runtime.Metadata.Borrow.Restore
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Iris
open PadIntegral (Read)

def result (r q : RegMap) := (Finish.restored r (q.set 10 (q.get 8)) callee).set 2 (r.get 2)

structure Ready (r : RegMap) (s : State) : Prop where
  sp : s.regs.get 2 = r.get 2 + (-224)
  saved : ∀ item ∈ callee, Read imageBank s.mem
    (s.regs.get 2 + item.2.signExtend 64) 8 (r.get item.1)

structure Post (r : RegMap) (s t : State) : Prop where
  regs : t.regs = result r s.regs
  stack : t.regs.get 2 = r.get 2
  saved : ∀ item ∈ callee, t.regs.get item.1 = r.get item.1
  value : t.regs.get 10 = s.regs.get 8
  gp : t.regs.get 3 = s.regs.get 3
  mem : t.mem = s.mem

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (r : RegMap) (s : State) : Binary.Contract GF :=
  Segment.contract cpu Unlock.restoredPC (jumpPc (r.get 1)) sites s (Post r s)

end M0.Runtime.Metadata.Borrow.Restore
