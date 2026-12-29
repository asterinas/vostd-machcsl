import M0.Runtime.Metadata.Borrow.Leave.Code
import M0.Runtime.Metadata.Borrow.Unlock.Spec
import M0.Runtime.Metadata.Borrow.Restore.Spec
import M0.Runtime.Metadata.Borrow.Preserve
import M0.Runtime.Metadata.Borrow.Unwind.Spec

/-! Successful return from the first borrow. The return address was
set by the caller's JALR. The remaining saved registers come from the
state just before constructing the closure. -/
namespace M0.Runtime.Metadata.Borrow.Leave
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation
open PadIntegral (Read)
open Report (Word)
open FrameMeta (metaSP)
open Unwind (rootSP)
open Iris

def Saved (r : RegMap) (m : Memory) :=
  ∀ item ∈ callee, Read imageBank m (rootSP + item.2.signExtend 64) 8 ((called r).get item.1)

structure Ready (r : RegMap) (n : BitVec 32) (s : State) : Prop where
  ptr : r.get 2 = metaSP
  sp : s.regs.get 2 = rootSP
  gp : bootGP s.regs
  table : Read imageBank s.mem (rootSP+8) 8 Acquire.table
  held : Word s.mem Acquire.lockPA 4 1
  count : Word s.mem preemptPA 4 (n+1)
  saved : Saved r s.mem

structure Post (r : RegMap) (n : BitVec 32) (s t : State) : Prop where
  ret : t.regs.get 1 = Borrow.returnPC
  stack : t.regs.get 2 = r.get 2
  saved : ∀ item ∈ callee, t.regs.get item.1 = (called r).get item.1
  gp : bootGP t.regs
  value : t.regs.get 10 = 0
  released : Word t.mem Acquire.lockPA 4 0
  counter : Word t.mem preemptPA 4 n
  trace : ∃ m, Writes s.mem m Acquire.lockPA 1 ∧ Writes m t.mem preemptPA 4

theorem Post.keep {r : RegMap} {n : BitVec 32} {s t : State}
    {p : PAddr} {k : Nat} {v : BitVec (8*k)}
    (done : Post r n s t) (h : Word s.mem p k v)
    (lock : apart Acquire.lockPA 1 p k := by decide +kernel)
    (guard : apart preemptPA 4 p k := by decide +kernel) : Word t.mem p k v := by
  obtain ⟨_,first,last⟩ := done.trace
  exact last.keep (first.keep h lock) guard

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (r : RegMap) (n : BitVec 32) (s : State) : Binary.Contract GF where
  entry := Leaf.done
  exitPC := Borrow.returnPC
  code := rows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post r n s t⌝ ∗ t.own cpu

end M0.Runtime.Metadata.Borrow.Leave
