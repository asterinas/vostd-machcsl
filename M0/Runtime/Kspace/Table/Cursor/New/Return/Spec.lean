import M0.Runtime.Kspace.Table.Cursor.New.Return.Code
import M0.Runtime.Kspace.Table.Cursor.New.Layout
import M0.Runtime.Metadata.Callee.Epilogue

/-! Return to an arbitrary saved PC. The caller receives the eight
words exactly as packed, including unconstrained payloads of absent
lock records. The two level bytes follow the last doubleword. -/
namespace M0.Runtime.Kspace.Table.Cursor.New.Return
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Pool.Transfer
open PadIntegral (Read)

set_option maxRecDepth 65536
set_option maxHeartbeats 2100000
open Iris

def output (d : Nat) := Stack.addr d + 208

def locks : Saves := [(10,0),(11,8),(12,16),(13,24),(14,32),(15,40),(16,48),(17,56)]

def suffix : Saves := [(10,64),(10,72),(19,80),(19,88),(9,96)]

def first (q : RegMap) (d : Nat) : Stores :=
  locks.map fun c => (output d + c.2.signExtend 64,q.get c.1)

def last (d : Nat) (source lo hi : PAddr) : Stores :=
  [(output d + 64,Stack.addr d + 327),(output d + 72,source),
    (output d + 80,lo),(output d + 88,lo),(output d + 96,hi)]

def words (q : RegMap) (d : Nat) (source lo hi : PAddr) := first q d ++ last d source lo hi

structure ReadyAt (s : State) (r : RegMap) (d : Nat) (source lo hi rank : PAddr) : Prop where
  layout : Layout d
  stack : s.regs.get 2 = sp d
  dest : s.regs.get 5 = output d
  level : s.regs.get 8 = rank
  stop : s.regs.get 9 = hi
  start : s.regs.get 19 = lo
  locals : FrameArgs s.mem d source hi
  space : Walk.StackSpace s.mem
  caller : r.get 2 = Stack.addr d
  saved : Callee.Frame.Saved sizeBytes (sp d) r s.mem

structure PostAt (s t : State) (r : RegMap) (d : Nat) (source lo hi rank : PAddr) : Prop where
  regs : ∀ k ∈ [1,2,8,9,18,19,20,21,22,23,24,25,26,27], t.regs.get k = r.get k
  gp : t.regs.get 3 = s.regs.get 3
  tp : t.regs.get 4 = s.regs.get 4
  fields : ∀ c ∈ words s.regs d source lo hi, Read imageBank t.mem c.1 8 c.2
  level : Read imageBank t.mem (output d + 104) 1 (rank.setWidth 8)
  current : Read imageBank t.mem (output d + 105) 1 (rank.setWidth 8)
  space : Walk.StackSpace t.mem
  writes : Writes s.mem t.mem (physical (output d)) 106

abbrev Ready (s : State) (r : RegMap) (d : Nat) (limit : PAddr) :=
  ReadyAt s r d Cursor.location (direct 0) (direct limit) (Cursor.level limit)

abbrev Post (s t : State) (r : RegMap) (d : Nat) (limit : PAddr) :=
  PostAt s t r d Cursor.location (direct 0) (direct limit) (Cursor.level limit)

def contractAt [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (r : RegMap) (d : Nat) (source lo hi rank : PAddr) : Binary.Contract GF :=
  Borrow.Segment.contract cpu entry (jumpPc (r.get 1)) sites s (fun t => PostAt s t r d source lo hi rank)

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (r : RegMap) (d : Nat) (limit : PAddr) : Binary.Contract GF :=
  contractAt cpu s r d Cursor.location (direct 0) (direct limit) (Cursor.level limit)

end M0.Runtime.Kspace.Table.Cursor.New.Return
