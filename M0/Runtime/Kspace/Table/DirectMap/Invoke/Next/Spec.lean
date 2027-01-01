import M0.Runtime.Kspace.Table.DirectMap.Mapper
import M0.Runtime.Kspace.Table.DirectMap.Page
import M0.Runtime.Kspace.Table.DirectMap.Spec
import M0.Runtime.Metadata.Scan.Route

/-! Serialize an arbitrary physical mapping request into its stack
argument. Bytes 5 through 7 are padding and are left unchanged. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Invoke.Next
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Pool.Transfer
open PadIntegral (Read)
open Iris

set_option maxRecDepth 65536
set_option maxHeartbeats 1900000

structure ReadyAt (c : Mapper) (s : State) (d : Nat) (pa target remaining : PAddr) (l : Page) : Prop where
  room : Cursor.Room d
  space : Walk.StackSpace s.mem
  stack : s.regs.get 2 = Stack.addr d
  address : s.regs.get 10 = pa
  level : s.regs.get 11 = l.tag
  width : s.regs.get 12 = l.word
  size : s.regs.get (Mapper.len c) = remaining
  target : s.regs.get (Mapper.virt c) = target
  flags : s.regs.get (Mapper.flags c) = (Mapper.attributes c).setWidth 64
  kind : s.regs.get (Mapper.kind c) = 2
  present : s.regs.get (Mapper.present c) = 1
  stride : s.regs.get (Mapper.step c) = 4096

abbrev Ready := ReadyAt .linear

structure PostAt (c : Mapper) (s t : State) (d : Nat) (pa target remaining : PAddr) (l : Page) : Prop where
  stack : t.regs.get 2 = Stack.addr d
  cursor : t.regs.get 10 = Stack.addr d + 48
  arg : t.regs.get 11 = Stack.addr d + 208
  width : t.regs.get 12 = l.word
  size : t.regs.get (Mapper.len c) = remaining - l.word
  target : t.regs.get (Mapper.virt c) = target + l.word
  following : t.regs.get (Mapper.ahead c) = pa + l.word
  ra : t.regs.get 1 = Mapper.returnPC c
  keeps : ∀ k : BitVec 5, k ∉ [1,10,11,Mapper.len c,Mapper.virt c,Mapper.ahead c] → t.regs.get k = s.regs.get k
  present : Read imageBank t.mem (Stack.addr d + 208) 1 1
  level : Read imageBank t.mem (Stack.addr d + 209) 1 l.level
  flags : Read imageBank t.mem (Stack.addr d + 210) 2 (Mapper.attributes c)
  kind : Read imageBank t.mem (Stack.addr d + 212) 1 2
  address : Read imageBank t.mem (Stack.addr d + 216) 8 pa
  space : Walk.StackSpace t.mem
  edits : ∃ m, Writes s.mem m (physical (Stack.addr d + 216)) 8 ∧
    Writes m t.mem (physical (Stack.addr d + 208)) 5
  writes : Writes s.mem t.mem (physical (Stack.addr d + 208)) 16

abbrev Post := PostAt .linear

def contractAt [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (c : Mapper) (s : State) (d : Nat) (pa target remaining : PAddr) (l : Page) : Binary.Contract GF :=
  Borrow.Segment.contract cpu (Mapper.advancePC c) exitPC (Mapper.invoke c) s (fun t => PostAt c s t d pa target remaining l)

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) := contractAt (GF := GF) cpu .linear

end M0.Runtime.Kspace.Table.DirectMap.Invoke.Next
