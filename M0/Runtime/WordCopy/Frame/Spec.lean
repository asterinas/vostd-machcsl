import M0.Runtime.WordCopy.Code
import M0.Runtime.Geometry.Move
import M0.Runtime.Metadata.Borrow.Segment.Arithmetic
import M0.Runtime.Metadata.Steps
import M0.Runtime.Kspace.Pool.Transfer.Caller.Large

/-! The wrapper needs a destination that can advance to the final
pointer without wrapping. Memory coverage and non-overlap are
obligations of the loop. This interface is independent of the bank. -/
namespace M0.Runtime.WordCopy.Frame
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open M0.KernelInit.Processors.Sites

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

def call (s : State) (dst src : PAddr) (n : Nat) : Geometry.Move.Call :=
  ⟨src,dst,n,s.regs.get 2,s.regs.get 1⟩

structure Args (s : State) (dst src : PAddr) (n : Nat) : Prop where
  dest : s.regs.get 10 = dst
  source : s.regs.get 11 = src
  len : s.regs.get 12 = WordCopy.bytes n
  aligned : dst.toNat % 8 = 0
  readAligned : src.toNat % 8 = 0
  long : 2 ≤ n
  bound : dst.toNat + 8*n < 2^64

structure Window (s t : State) (dst src : PAddr) (n : Nat) : Prop where
  link : t.regs.get 1 = s.regs.get 1
  stack : t.regs.get 2 = s.regs.get 2 - 16
  start : t.regs.get 11 = src
  size : t.regs.get 12 = WordCopy.bytes n
  bytes : t.regs.get 15 = WordCopy.bytes n
  stop : t.regs.get 13 = dst + WordCopy.bytes n
  keeps : ∀ k : BitVec 5, k ∉ [2,6,11,12,13,14,15,16,17] → t.regs.get k = s.regs.get k

structure Restored (s t : State) : Prop where
  stack : t.regs.get 2 = s.regs.get 2
  link : t.regs.get 1 = s.regs.get 1
  dest : t.regs.get 10 = s.regs.get 10
  keeps : ∀ k : BitVec 5, k ∉ [6,11,12,13,14,15,16,17] → t.regs.get k = s.regs.get k

variable {dst src : PAddr} {n : Nat} {s t u : State} {bank : RamBank}

theorem Window.hold (h : Window s t dst src n)
    (keeps : ∀ k : BitVec 5, k ∉ [14,16,17] → u.regs.get k = t.regs.get k) :
    Window s u dst src n := by
  refine ⟨(keeps 1 (by decide)).trans h.link,(keeps 2 (by decide)).trans h.stack,
    (keeps 11 (by decide)).trans h.start,(keeps 12 (by decide)).trans h.size,
    (keeps 15 (by decide)).trans h.bytes,(keeps 13 (by decide)).trans h.stop,?_⟩
  intro k hit
  refine (keeps k ?_).trans (h.keeps k hit)
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hit ⊢
  exact ⟨hit.2.2.2.2.2.1,hit.2.2.2.2.2.2.2⟩

end M0.Runtime.WordCopy.Frame
