import M0.Runtime.Kspace.Table.DirectMap.Replace.Return.Code
import M0.Runtime.Kspace.Table.DirectMap.Replace.Spec
import M0.Runtime.Kspace.Table.DirectMap.Invoke.Area
import M0.Runtime.Metadata.Callee.Epilogue

/-! A vacant entry carries the single-byte result tag four. The
caller receives the 64-bit discriminant two and no payload. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Replace.Return
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)

set_option maxRecDepth 32768
set_option maxHeartbeats 1800000

open PadIntegral (Read)
open Cursor.Dfs.Start (Depth)

variable {b : BootConfig} {s t u v : State} {m m' : Memory} {a limit old : PAddr}
    {d k : Nat} {n : BitVec 16}

variable {w x : State} {r : RegMap} {word : PAddr} {i : Nat}
open Prologue (slots)

structure Ready (s : State) (r : RegMap) (d : Nat) : Prop where
  room : Cursor.Room d
  lower : 256 ≤ d
  stack : s.regs.get 2 = Stack.addr (depth d)
  caller : r.get 2 = Enter.sp d
  receiver : s.regs.get 8 = Enter.sp d + 24
  tag : Word s.mem (physical (Stack.addr (depth d) + 8)) 1 4
  saved : Prologue.Saved (depth d) r s.mem
  space : Walk.StackSpace s.mem

def restored : List (BitVec 5) := [1,2,8,9,18,19,20]

structure Post (s t : State) (r : RegMap) (d : Nat) : Prop where
  stack : t.regs.get 2 = Enter.sp d
  result : Read imageBank t.mem (Enter.sp d + 24) 8 2
  regs : ∀ k : BitVec 5, t.regs.get k =
    if k ∈ restored then r.get k else if k = 10 then 2 else if k = 11 then 1 else s.regs.get k
  writes : Writes s.mem t.mem (physical (Enter.sp d + 24)) 8
  space : Walk.StackSpace t.mem

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (r : RegMap) (d : Nat) : Binary.Contract GF :=
  Segment.contract cpu entry (jumpPc (r.get 1)) sites s (fun t => Post s t r d)

end M0.Runtime.Kspace.Table.DirectMap.Replace.Return
