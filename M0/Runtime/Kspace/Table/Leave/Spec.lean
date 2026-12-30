import M0.Runtime.Kspace.Table.Leave.Code
import M0.Runtime.Kspace.Next.Spec
import M0.Runtime.Metadata.Callee.Epilogue

/-! The constructor returns the same root descriptor held in s0.
The caller supplies its stack frame and previous preemption counter.
The two final writes are confined to the lock byte and the CPU-local
counter. No page contents are touched. -/
namespace M0.Runtime.Kspace.Table.Leave
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow Iris
open PadIntegral (Read)
open Report (Word)

def counter (s : State) := physical (Borrow.Guard.counter s.regs)
def exitPC (r : RegMap) := jumpPc (r.get 1)
def Saved (r : RegMap) (sp : PAddr) (m : Memory) :=
  ∀ c ∈ Next.tableSave, Read imageBank m (sp + c.2.signExtend 64) 8 (r.get c.1)

def Layout (sp : PAddr) := Next.tableSave.all (fun c =>
  (Span.mk initStackPA initStackSize (fun _ => 0)).covers
    (physical (sp + c.2.signExtend 64)) 8) = true

structure Ready (b : BootConfig) (r : RegMap) (s : State) (a sp : PAddr) (x : BitVec 32) : Prop where
  stack : s.regs.get 2 = sp
  parent : s.regs.get 8 = Slot.va a 0
  root : Read imageBank s.mem sp 8 (Slot.va a 0)
  frame : Slot.Frame b a
  byte : Has s.mem (Unlock.flag b a) 1
  guard : Borrow.Guard.Ready (x+1) s
  above : initStackPA.toNat + initStackSize ≤ (counter s).toNat
  below : (counter s).toNat + 4 ≤ Input.Tail.apPA.toNat
  layout : Layout sp
  saved : Saved r sp s.mem
  oldSP : sp + 112 = r.get 2

structure Post (b : BootConfig) (r : RegMap) (s t : State) (a : PAddr) (x : BitVec 32) : Prop where
  result : t.regs.get 10 = Slot.va a 0
  restored : ∀ k ∈ [1,2,8,9,18,19,20,21,22,23], t.regs.get k = r.get k
  keeps : ∀ k : BitVec 5, k ∉ [1,2,8,9,10,11,12,18,19,20,21,22,23] → t.regs.get k = s.regs.get k
  unlocked : Word t.mem (Unlock.flag b a) 1 0
  count : Word t.mem (counter s) 4 x
  writes : ∃ m, Writes s.mem m (Unlock.flag b a) 1 ∧ Writes m t.mem (counter s) 4

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (b : BootConfig) (r : RegMap) (s : State) (a : PAddr) (x : BitVec 32) :
    Binary.Contract GF where
  entry := entry
  exitPC := exitPC r
  code := rows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post b r s t a x⌝ ∗ t.own cpu

end M0.Runtime.Kspace.Table.Leave
