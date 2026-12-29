import M0.Runtime.Metadata.Track.Code
import M0.Runtime.Metadata.Borrow.Segment.Contract
import M0.Runtime.Metadata.Borrow.Cells
import M0.Runtime.Metadata.Borrow.Walk.Link

/-! Publish the tracked physical interval. The backing descriptor
allocation is distinct from the interval it describes. Its rounded
physical bounds are spilled for the allocator scan that follows. -/
namespace M0.Runtime.Metadata.Track
open MachCSL M0.Early Allocation Borrow
open FrameMeta (metaSP)
open PadIntegral (Read)
open Report (Word)

structure Region where
  start : PAddr
  limit : PAddr
  pages : PAddr
  base : PAddr

def Region.stop (d : Region) := (d.pages <<< 12) + d.base

def region (b : BootConfig) : Region :=
  ⟨FrameMeta.trackedStart b,b.limit,Descriptor.pages b,(selectedCursor b).tail⟩

structure Ready (s : State) (d : Region) : Prop where
  returned : s.regs.get 10 = 0
  sp : s.regs.get 2 = metaSP
  limit : s.regs.get 18 = d.limit
  start : Read imageBank s.mem (metaSP+16) 8 d.start
  pages : Read imageBank s.mem (metaSP+24) 8 d.pages
  base : Read imageBank s.mem (metaSP+32) 8 d.base
  lower : Has s.mem trackingStartPA 8
  upper : Has s.mem trackingPA 8
  space : Walk.StackSpace s.mem

structure Published (d : Region) (m : Memory) : Prop where
  beginAt : Word m trackingStartPA 8 d.start
  endAt : Word m trackingPA 8 d.limit

structure Bounds (d : Region) (m : Memory) : Prop where
  first : Read imageBank m (metaSP+40) 8 d.base
  last : Read imageBank m (metaSP+48) 8 d.stop

structure Post (s t : State) (d : Region) : Prop where
  sp : t.regs.get 2 = metaSP
  allocator : t.regs.get 10 = KA.allocator
  one : t.regs.get 11 = 1
  info : t.regs.get 9 = Track.startBase
  keeps : ∀ (k : BitVec 5), k ∉ [9,10,11,12] → t.regs.get k = s.regs.get k
  published : Published d t.mem
  bounds : Bounds d t.mem
  space : Walk.StackSpace t.mem
  trace : ∃ u m, Writes s.mem u trackingStartPA 8 ∧ Writes u m trackingPA 8 ∧
    Writes m t.mem (physical (metaSP+40)) 16

open Iris
def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (d : Region) : Binary.Contract GF :=
  Segment.contract cpu Borrow.returnPC exitPC sites s (fun t => Post s t d)

end M0.Runtime.Metadata.Track
