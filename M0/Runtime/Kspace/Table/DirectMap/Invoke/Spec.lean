import M0.Runtime.Kspace.Table.DirectMap.Invoke.Next.Spec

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
  stride : s.regs.get 21 = 4096

abbrev Post (s t : State) (d : Nat) (limit : PAddr) (l : Depth) :=
  Next.Post s t d 0 (direct 0) limit (.large l)

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (d : Nat) (limit : PAddr) (l : Depth) : Binary.Contract GF :=
  Next.contract cpu s d 0 (direct 0) limit (.large l)

end M0.Runtime.Kspace.Table.DirectMap.Invoke
