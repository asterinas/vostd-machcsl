import M0.Runtime.Kspace.Table.DirectMap.Loop.Code
import M0.Runtime.Kspace.Table.DirectMap.Choose.Link
import M0.Runtime.Kspace.Table.DirectMap.Invoke.Next.Linear

/-! A loop iteration begins at the return from CursorMut::map. With
nothing left, stop at the cursor destructor setup. Otherwise advance to
the next map call. The physical offset and remaining length sum to the
same exclusive end on each iteration. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Loop
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris
open Cursor.Dfs.Start (Depth)

set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
open Iris.BI Iris.ProofMode
variable {s t u : State} {d : Nat} {pa n limit : PAddr}

def selected (pa n : PAddr) := largest pa (direct pa) n

structure Range (limit pa n : PAddr) : Prop where
  bounds : Cursor.Range limit
  account : pa.toNat + n.toNat = limit.toNat
  aligned : pa.toNat % 4096 = 0

structure Ready (s : State) (d : Nat) (pa n : PAddr) : Prop where
  room : Cursor.Room d
  space : Walk.StackSpace s.mem
  stack : s.regs.get 2 = Stack.addr d
  address : s.regs.get 25 = pa
  size : s.regs.get 19 = n
  target : s.regs.get 20 = direct pa
  stride : s.regs.get 21 = 4096
  flags : s.regs.get 22 = 0x304
  kind : s.regs.get 23 = 2
  present : s.regs.get 24 = 1

def Sent (s t : State) (d : Nat) (pa n : PAddr) :=
  ∃ u, Invoke.Next.Ready u d pa (direct pa) n (selected pa n) ∧ u.mem = s.mem ∧
    (u.regs.get 3 = s.regs.get 3 ∧ savedBounds u = savedBounds s) ∧
      Invoke.Next.Post u t d pa (direct pa) n (selected pa n)

def Post (s t : State) (d : Nat) (pa n : PAddr) :=
  if n = 0 then t = s.set 10 pa else Sent s t d pa n

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (d : Nat) (pa n : PAddr) : Binary.Contract GF where
  entry := returnPC
  exitPC := targetPC n
  code := rows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post s t d pa n⌝ ∗ t.own cpu

end M0.Runtime.Kspace.Table.DirectMap.Loop
