import M0.Runtime.Metadata.Scan.Code
import M0.Runtime.Metadata.Scan.Model
import M0.Runtime.Metadata.Snapshot.Spec
import M0.Runtime.Metadata.Scan.Route

/-! State boundaries for iteration over both consumed ranges. Scratch
writes occupy the iterator fields in the metadata caller's frame and
leave the captured allocation and the two allocator ranges intact. -/
namespace M0.Runtime.Metadata.Scan
open MachCSL M0.Early Allocation Borrow Iris
open FrameMeta (metaSP)
open PadIntegral (Read)
open Report (Word)

abbrev scratch := physical (metaSP+112)
abbrev Edit (m n : Memory) := Writes m n scratch 112

structure Inputs (m : Model) (mem : Memory) : Prop where
  ordered : m.d.base < m.d.stop
  bounds : Track.Bounds m.d mem
  pools : Snapshot.Saved mem m.arena m.low m.high
  published : Track.Published m.d mem
  space : Walk.StackSpace mem

structure Ready (m : Model) (s : State) : Prop extends Inputs m s.mem where
  sp : s.regs.get 2 = metaSP
  offset : s.regs.get 24 = 0
  fresh : s.regs.get 11 = 0

structure Constants (r : RegMap) : Prop where
  sp : r.get 2 = metaSP
  pools : r.get 18 = metaSP+56
  buffer : r.get 19 = metaSP+112
  cap : r.get 20 = 32
  first : r.get 21 = -16
  last : r.get 22 = -32

structure Header (m : Model) (k : Pool) (t : State) : Prop extends Constants t.regs where
  base : t.regs.get 26 = m.d.base
  stop : t.regs.get 25 = m.d.stop
  offset : t.regs.get 24 = k.offset
  ptr : t.regs.get 14 = k.index

structure Pair (m : Model) (k : Pool) (t : State) : Prop extends Constants t.regs where
  base : t.regs.get 26 = m.d.base
  stop : t.regs.get 25 = m.d.stop
  firstStart : t.regs.get 17 = (m.left k).lo
  firstStop : t.regs.get 15 = (m.left k).hi
  lastStart : t.regs.get 13 = (m.right k).lo
  lastStop : t.regs.get 10 = (m.right k).hi
  ptr : t.regs.get 14 = k.index
  count : t.regs.get 16 = k.countdown

structure Choice (m : Model) (i : Item) (t : State) : Prop extends Pair m i.pool t where
  side : t.regs.get 23 = i.side.index
  lo : t.regs.get 11 = (m.piece i).lo
  hi : t.regs.get 12 = (m.piece i).hi
  valid : (m.piece i).nonempty = true

structure Pending (m : Model) (k : Pool) (mem : Memory) : Prop where
  start : Read imageBank mem (metaSP+128) 8 (m.right k).lo
  stop : Read imageBank mem (metaSP+136) 8 (m.right k).hi

structure Prepared (m : Model) (i : Item) (t : State) : Prop extends Constants t.regs where
  offset : t.regs.get 24 = i.pool.next
  side : t.regs.get 23 = i.side.index
  lo : t.regs.get 11 = (m.piece i).lo
  hi : t.regs.get 12 = (m.piece i).hi
  valid : (m.piece i).nonempty = true
  pending : Pending m i.pool t.mem

structure Called (m : Model) (i : Item) (t : State) : Prop extends Prepared m i t where
  ret : t.regs.get 1 = returnPC
  result : t.regs.get 10 = metaSP+224

structure Progress (s t : State) : Prop where
  edit : Edit s.mem t.mem
  gp : t.regs.get 3 = s.regs.get 3
  frame : t.regs.get 8 = s.regs.get 8
  info : t.regs.get 9 = s.regs.get 9

def endpoint : Option Item → PAddr
  | some _ => Claim.fromUnused
  | none => emptyPC

def Outcome (m : Model) (t : State) : Option Item → Prop
  | some i => Called m i t
  | none => Constants t.regs

structure Post (m : Model) (s t : State) : Prop extends Progress s t where
  inputs : Inputs m t.mem
  outcome : Outcome m t m.first

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (m : Model) (s : State) : Binary.Contract GF :=
  Segment.contract cpu entry (endpoint m.first) sites s (Post m s)

end M0.Runtime.Metadata.Scan
