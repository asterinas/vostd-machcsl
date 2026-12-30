import M0.Runtime.Kspace.Table.DirectMap.Code
import M0.Runtime.Kspace.Table.Cursor.Copy.Spec
import M0.Runtime.Kspace.Table.Cursor.Bounds
import M0.Runtime.Kspace.Table.Cursor.Dfs.Start.Span

/-! The first mapping covers a prefix of physical addresses at
the direct-map base. Both candidate sizes fit the alignment. -/
namespace M0.Runtime.Kspace.Table.DirectMap
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Pool.Transfer
open PadIntegral (Read)
open Iris
open Cursor.Dfs.Start (Depth)

set_option maxRecDepth 32768
set_option maxHeartbeats 2100000

variable {s t u : State} {d : Nat} {v w x y limit : PAddr} {l : Depth}

def first (limit : PAddr) : Depth := if Cursor.wide limit then .fourth else .third

theorem firstWidth (limit : PAddr) : (first limit).width =
    if 2^39 ≤ limit.toNat then 2^39 else 2^30 := by
  simp only [first,Cursor.wide,decide_eq_true_eq]
  split <;> rfl

theorem fits (h : Cursor.Range limit) : (first limit).width ≤ limit.toNat := by
  rw [firstWidth]
  split
  · assumption
  exact h.low

structure Ready (s : State) (d : Nat) (limit v w x y : PAddr) : Prop where
  room : Cursor.Room d
  range : Cursor.Range limit
  stack : s.regs.get 2 = Stack.addr d
  space : Walk.StackSpace s.mem
  size : s.regs.get 19 = limit
  high : s.regs.get 21 = direct limit
  tag : s.regs.get 20 = v
  first : Read imageBank s.mem (Stack.addr d + 160) 8 w
  second : Read imageBank s.mem (Stack.addr d + 168) 8 x
  third : Read imageBank s.mem (Stack.addr d + 176) 8 y

structure Begin (s : State) (d : Nat) (limit : PAddr) : Prop where
  stack : s.regs.get 2 = Stack.addr d
  space : Walk.StackSpace s.mem
  size : s.regs.get 19 = limit
  target : s.regs.get 20 = direct 0
  stride : s.regs.get 21 = 4096
  flags : s.regs.get 22 = 0x304
  kind : s.regs.get 23 = 2
  present : s.regs.get 24 = 1
  address : s.regs.get 10 = 0

def header (d : Nat) (v w x y : PAddr) : Stores :=
  [(Stack.addr d + 48,v),(Stack.addr d + 56,w),(Stack.addr d + 64,x),(Stack.addr d + 72,y)]

def headerSlots : Saves := [(20,48),(10,56),(11,64),(12,72)]

structure Initialized (s t : State) (d : Nat) (v w x y : PAddr) : Prop where
  tag : Read imageBank t.mem (Stack.addr d + 48) 8 v
  first : Read imageBank t.mem (Stack.addr d + 56) 8 w
  second : Read imageBank t.mem (Stack.addr d + 64) 8 x
  third : Read imageBank t.mem (Stack.addr d + 72) 8 y
  edits : ∃ m, Writes s.mem m (physical (Stack.addr d + 48)) 32 ∧
    Writes m t.mem (physical (Stack.addr d + 208)) 8

end M0.Runtime.Kspace.Table.DirectMap
