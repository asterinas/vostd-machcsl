import M0.Runtime.Kspace.Table.AllocEntry.Code
import M0.Runtime.Kspace.Table.Enter.Spec
import M0.Runtime.Kspace.Next.Spec
import M0.Runtime.Metadata.Borrow.Slot.Field

/-! The stack index denotes SP after pushing the 96-byte frame. The
caller supplies a pointer to a mutable entry and a parent descriptor.
Only the level and the valid bit decide whether to allocate. The saved
return PC, guard and call-site argument are unconstrained. -/
namespace M0.Runtime.Kspace.Table.AllocEntry
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow Iris
open Report (Word)
open Pool.Transfer (Slots)

def top (d : Nat) := Stack.addr (d+96)
def spill (d : Nat) := physical (Stack.addr (d+24))
def slots : Saves := (Callee.Frame.slots 96).take 9
def spills (d : Nat) (r : RegMap) := assignments (r.set 2 (Stack.addr d)) slots

def Saved (r : RegMap) (d : Nat) (m : Memory) : Prop :=
  ∀ x ∈ slots, PadIntegral.Read imageBank m (Stack.addr d + x.2.signExtend 64) 8 (r.get x.1)

structure Room (d : Nat) : Prop where
  aligned : d % 8 = 0
  upper : d+128 ≤ initStackSize

structure Ready (b : BootConfig) (s : State) (root : PAddr) (d idx : Nat)
    (value : PAddr) (l : BitVec 8) : Prop where
  input : Enter.Input s root (top d) idx value
  space : Walk.StackSpace s.mem
  room : Room d
  frame : Slot.Frame b root
  level : Word s.mem (Slot.pa b root 0 + 3) 1 l

structure Allocate (img : Image) (s : State) (value : PAddr) (l : BitVec 8) : Prop where
  inner : l ≠ 1
  empty : value &&& 1 = 0
  ro : ReadOnly img s.mem
  data : Next.ImageOK img

def Upper (r q : RegMap) := ∀ k : BitVec 5, k ∈ [3,24,25,26,27] → q.get k = r.get k
def Restored (r q : RegMap) :=
  ∀ k : BitVec 5, k ∈ [1,2,3,8,9,18,19,20,21,22,23,24,25,26,27] → q.get k = r.get k

structure Called (s t : State) (d : Nat) (l : BitVec 8) : Prop where
  stack : t.regs.get 2 = Stack.addr d
  ret : t.regs.get 1 = allocReturn
  align : t.regs.get 11 = 4096
  size : t.regs.get 12 = 4096
  arg : t.regs.get 8 = top d + 8
  location : t.regs.get 18 = s.regs.get 12
  token : t.regs.get 19 = s.regs.get 11
  parent : t.regs.get 20 = top d
  level : t.regs.get 21 = l.setWidth 64
  upper : Upper s.regs t.regs
  saved : Saved s.regs d t.mem
  writes : Writes s.mem t.mem (spill d) 72

theorem Called.request {s t : State} {d : Nat} {l : BitVec 8} (out : Called s t d l) :
    t.regs.get 11 ≤ 4096 ∧ t.regs.get 12 = 4096 :=
  ⟨by rw [out.align]; decide, out.size⟩

structure Unchanged (s t : State) (d : Nat) : Prop where
  result : t.regs.get 10 = 0
  restored : Restored s.regs t.regs
  writes : Writes s.mem t.mem (spill d) 72

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def contract (cpu : CPU) (s : State) (d : Nat) (l : BitVec 8) : Binary.Contract GF where
  entry := entry
  exitPC := Next.allocator
  code := startRows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Called s t d l⌝ ∗ t.own cpu

end M0.Runtime.Kspace.Table.AllocEntry
