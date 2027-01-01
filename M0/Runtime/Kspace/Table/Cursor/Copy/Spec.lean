import M0.Runtime.Kspace.Table.Cursor.Copy.Code
import M0.Runtime.Kspace.Table.Cursor.New.Return.Spec
import M0.Runtime.Kspace.Pool.Transfer.Caller.Large

/-! At the Rust Result check the success discriminant need only
differ from 2. All three payload words, including padding, are opaque. -/
namespace M0.Runtime.Kspace.Table.Cursor.Copy
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Pool.Transfer
open PadIntegral (Read)
open Iris

set_option maxRecDepth 32768
set_option maxHeartbeats 1800000

variable {s t u : State} {d : Nat} {v w x y limit : PAddr}

def slots : Saves := [(10,160),(11,168),(12,176)]
def staging (d : Nat) (w x y : PAddr) : Stores :=
  [(Stack.addr d + 160,w),(Stack.addr d + 168,x),(Stack.addr d + 176,y)]

structure Ready (s : State) (d : Nat) (v w x y : PAddr) : Prop where
  room : Room d
  stack : s.regs.get 2 = Stack.addr d
  space : Walk.StackSpace s.mem
  tag : Read imageBank s.mem (Stack.addr d + 208) 8 v
  first : Read imageBank s.mem (Stack.addr d + 216) 8 w
  second : Read imageBank s.mem (Stack.addr d + 224) 8 x
  third : Read imageBank s.mem (Stack.addr d + 232) 8 y
  success : v ≠ 2

structure PostAt (c : Call) (s t : State) (d : Nat) (v w x y : PAddr) : Prop where
  stack : t.regs.get 2 = Stack.addr d
  dest : t.regs.get 10 = Stack.addr d + 80
  src : t.regs.get 11 = Stack.addr d + 240
  size : t.regs.get 12 = 80
  link : t.regs.get 1 = c.returnPC
  tag : t.regs.get c.tag = v
  keeps : ∀ k : BitVec 5, k ∉ [1,10,11,12,13,c.tag] → t.regs.get k = s.regs.get k
  first : Read imageBank t.mem (Stack.addr d + 160) 8 w
  second : Read imageBank t.mem (Stack.addr d + 168) 8 x
  third : Read imageBank t.mem (Stack.addr d + 176) 8 y
  space : Walk.StackSpace t.mem
  writes : Writes s.mem t.mem (physical (Stack.addr d + 160)) 24

abbrev Post := PostAt .linear

def contractAt [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (c : Call) (s : State) (d : Nat) (v w x y : PAddr) : Binary.Contract GF :=
  Borrow.Segment.contract cpu c.entry exitPC c.sites s (fun t => PostAt c s t d v w x y)

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) := contractAt (GF := GF) cpu .linear

end M0.Runtime.Kspace.Table.Cursor.Copy
