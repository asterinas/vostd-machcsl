import M0.Runtime.Kspace.Table.DirectMap.Tail.Code
import M0.Runtime.Kspace.Table.DirectMap.Enter.Spec
import M0.Runtime.Metadata.Callee.Epilogue
import M0.Runtime.Metadata.Scan.Route

/-! The mapping cursor lives in s0 on return from replacement. It
must be passed to the tail callee before restoring the caller's s0. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Tail
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Metadata Metadata.Borrow Iris
open PadIntegral (Read)
open M0.Runtime.Kspace.Table.DirectMap.Enter (sp slots)

set_option maxRecDepth 65536
set_option maxHeartbeats 1700000

variable {s t : State} {r : RegMap} {d : Nat}

structure Ready (s : State) (r : RegMap) (d : Nat) : Prop where
  lower : 160 ≤ d
  stack : s.regs.get 2 = sp d
  caller : r.get 2 = Stack.addr d
  saved : Enter.Saved d r s.mem
  empty : Read imageBank s.mem (sp d + 24) 8 2

structure Post (s t : State) (r : RegMap) : Prop where
  mem : t.mem = s.mem
  stack : t.regs.get 2 = r.get 2
  ra : t.regs.get 1 = r.get 1
  cursor : t.regs.get 10 = s.regs.get 8
  restored : ∀ k : BitVec 5, k ∈ slots.map Prod.fst → t.regs.get k = r.get k
  keeps : ∀ k : BitVec 5, k ∉ [2,6,10,11] → k ∉ slots.map Prod.fst →
    t.regs.get k = s.regs.get k

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (r : RegMap) : Binary.Contract GF :=
  Segment.contract cpu entry exitPC sites s (fun t => Post s t r)

end M0.Runtime.Kspace.Table.DirectMap.Tail
