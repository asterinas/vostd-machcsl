import M0.Runtime.Kspace.Table.Boot.KernelMap.Args.Code
import M0.Runtime.Kspace.Table.Largest.Spec
import M0.Runtime.Kspace.Table.Cursor.Copy.Link

/-! The third invocation of largest_pages puts its three-word iterator
at sp+184. The length passed in s3 has already been checked by the
region selector. -/
namespace M0.Runtime.Kspace.Table.Boot.KernelMap.Args
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Pool.Transfer
open PadIntegral (Read)
open Iris

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

variable {s t u v : State} {pa va n tag w x y : PAddr} {d : Nat}

structure Ready (s : State) (d : Nat) (pa va n tag w x y : PAddr) : Prop where
  room : Cursor.Room d
  stack : s.regs.get 2 = Stack.addr d
  space : Walk.StackSpace s.mem
  start : s.regs.get 9 = pa
  base : s.regs.get 18 = va
  bytes : s.regs.get 19 = n
  flag : s.regs.get 20 = tag
  first : Read imageBank s.mem (Stack.addr d + 160) 8 w
  second : Read imageBank s.mem (Stack.addr d + 168) 8 x
  third : Read imageBank s.mem (Stack.addr d + 176) 8 y

structure Post (s t : State) (d : Nat) (pa va n tag w x y : PAddr) : Prop where
  stack : t.regs.get 2 = Stack.addr d
  space : Walk.StackSpace t.mem
  dest : t.regs.get 10 = Stack.addr d + 184
  low : t.regs.get 11 = va
  high : t.regs.get 12 = pa
  bytes : t.regs.get 13 = n
  ra : t.regs.get 1 = returnPC
  gp : t.regs.get 3 = s.regs.get 3
  root : t.regs.get 8 = s.regs.get 8
  init : DirectMap.Initialized s t d tag w x y
  writes : Writes s.mem t.mem (physical (Stack.addr d + 48)) 32

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (d : Nat) (pa va n tag w x y : PAddr) : Binary.Contract GF where
  entry := entry
  exitPC := Largest.entry
  code := rows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post s t d pa va n tag w x y⌝ ∗ t.own cpu

end M0.Runtime.Kspace.Table.Boot.KernelMap.Args
