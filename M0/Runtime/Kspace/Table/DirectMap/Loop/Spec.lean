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

/-- A page iterator may start at unrelated physical and virtual
addresses. The alignment and the two exclusive bounds also cover the
last return, with a zero remaining length. -/
structure RangeAt (pa va n : PAddr) : Prop where
  nonzero : va ≠ 0
  physical : pa.toNat + n.toNat < 2^64
  virtual : va.toNat + n.toNat < 2^64
  aligned : pa.toNat % 4096 = 0
  target : va.toNat % 4096 = 0
  multiple : n.toNat % 4096 = 0

structure Progress (pa va n : PAddr) (l : Page) : Prop where
  range : RangeAt (pa + l.word) (va + l.word) (n - l.word)
  smaller : (n - l.word).toNat < n.toNat
  account : (n - l.word).toNat + l.width = n.toNat
  physical : (pa + l.word).toNat = pa.toNat + l.width
  virtual : (va + l.word).toNat = va.toNat + l.width

structure ReadyAt (c : Mapper) (s : State) (d : Nat) (pa va n : PAddr) : Prop where
  room : Cursor.Room d
  space : Walk.StackSpace s.mem
  stack : s.regs.get 2 = Stack.addr d
  address : s.regs.get (Mapper.ahead c) = pa
  size : s.regs.get (Mapper.len c) = n
  target : s.regs.get (Mapper.virt c) = va
  stride : s.regs.get (Mapper.step c) = 4096
  flags : s.regs.get (Mapper.flags c) = (Mapper.attributes c).setWidth 64
  kind : s.regs.get (Mapper.kind c) = 2
  present : s.regs.get (Mapper.present c) = 1

abbrev Ready (s : State) (d : Nat) (pa n : PAddr) :=
  ReadyAt .linear s d pa (direct pa) n

def SentAt (c : Mapper) (s t : State) (d : Nat) (pa va n : PAddr) : Prop :=
  ∃ u, Invoke.Next.ReadyAt c u d pa va n (largest pa va n) ∧ u.mem = s.mem ∧
    (u.regs.get 3 = s.regs.get 3 ∧ savedBounds u = savedBounds s) ∧
      Invoke.Next.PostAt c u t d pa va n (largest pa va n)

/-- The linear view exposes the selected direct-map level and its
specialized descriptor-preservation lemmas to existing callers. -/
def Sent (s t : State) (d : Nat) (pa n : PAddr) :=
  ∃ u, Invoke.Next.Ready u d pa (direct pa) n (selected pa n) ∧ u.mem = s.mem ∧
    (u.regs.get 3 = s.regs.get 3 ∧ savedBounds u = savedBounds s) ∧
      Invoke.Next.Post u t d pa (direct pa) n (selected pa n)

def PostAt (c : Mapper) (s t : State) (d : Nat) (pa va n : PAddr) :=
  if n = 0 then t = s.set 10 pa else SentAt c s t d pa va n

def Post (s t : State) (d : Nat) (pa n : PAddr) :=
  if n = 0 then t = s.set 10 pa else Sent s t d pa n

def contractAt [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (c : Mapper) (s : State) (d : Nat) (pa va n : PAddr) : Binary.Contract GF where
  entry := Mapper.returnPC c
  exitPC := targetPCAt c n
  code := rowsAt c
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜PostAt c s t d pa va n⌝ ∗ t.own cpu

abbrev contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (d : Nat) (pa n : PAddr) : Binary.Contract GF :=
  contractAt cpu .linear s d pa (direct pa) n

end M0.Runtime.Kspace.Table.DirectMap.Loop
