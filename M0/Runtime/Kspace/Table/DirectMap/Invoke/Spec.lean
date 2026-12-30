import M0.Runtime.Kspace.Table.DirectMap.Spec
import M0.Runtime.Metadata.Scan.Route

/-! Serialize the first physical mapping request into its stack
argument. Bytes 5 through 7 are padding and are left unchanged. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Invoke
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Pool.Transfer
open PadIntegral (Read)
open Cursor.Dfs.Start (Depth)
open Iris

set_option maxRecDepth 65536
set_option maxHeartbeats 1900000

structure Ready (s : State) (d : Nat) (limit : PAddr) (l : Depth) : Prop where
  chosen : l = first limit
  room : Cursor.Room d
  range : Cursor.Range limit
  space : Walk.StackSpace s.mem
  stack : s.regs.get 2 = Stack.addr d
  address : s.regs.get 10 = 0
  level : s.regs.get 11 = l.tag
  width : s.regs.get 12 = l.word
  size : s.regs.get 19 = limit
  target : s.regs.get 20 = direct 0
  flags : s.regs.get 22 = 0x304
  kind : s.regs.get 23 = 2
  present : s.regs.get 24 = 1

structure Post (s t : State) (d : Nat) (limit : PAddr) (l : Depth) : Prop where
  stack : t.regs.get 2 = Stack.addr d
  cursor : t.regs.get 10 = Stack.addr d + 48
  arg : t.regs.get 11 = Stack.addr d + 208
  width : t.regs.get 12 = l.word
  size : t.regs.get 19 = limit - l.word
  target : t.regs.get 20 = direct 0 + l.word
  following : t.regs.get 25 = l.word
  ra : t.regs.get 1 = returnPC
  keeps : ∀ k : BitVec 5, k ∉ [1,10,11,19,20,25] → t.regs.get k = s.regs.get k
  present : Read imageBank t.mem (Stack.addr d + 208) 1 1
  level : Read imageBank t.mem (Stack.addr d + 209) 1 l.level
  flags : Read imageBank t.mem (Stack.addr d + 210) 2 0x304
  kind : Read imageBank t.mem (Stack.addr d + 212) 1 2
  address : Read imageBank t.mem (Stack.addr d + 216) 8 0
  space : Walk.StackSpace t.mem
  edits : ∃ m, Writes s.mem m (physical (Stack.addr d + 216)) 8 ∧
    Writes m t.mem (physical (Stack.addr d + 208)) 5
  writes : Writes s.mem t.mem (physical (Stack.addr d + 208)) 16

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (d : Nat) (limit : PAddr) (l : Depth) : Binary.Contract GF :=
  Borrow.Segment.contract cpu advancePC exitPC invoke s (fun t => Post s t d limit l)

end M0.Runtime.Kspace.Table.DirectMap.Invoke
