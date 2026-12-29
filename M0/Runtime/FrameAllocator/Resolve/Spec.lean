import M0.Runtime.FrameAllocator.Resolve.Code
import M0.Runtime.Metadata.Unused.Spec

namespace M0.Runtime.FrameAllocator.Resolve
open MachCSL M0.Early Metadata Metadata.Borrow Allocation Iris
open PadIntegral (Read)

def below (b : BootConfig) (a : PAddr) := decide (a < FrameMeta.trackedStart b)
def above (b : BootConfig) (a : PAddr) := decide (b.limit ≤ a)
def trace (b : BootConfig) (a : PAddr) := sites (below b a) (above b a)

/-- The output is an eight-byte pointer after a one-byte discriminant
    and its possible error code. The two stores leave padding intact. -/
structure Output (dst : PAddr) (m : Memory) : Prop where
  tag : legal dst 1 imageBank = true
  err : legal (dst+1) 1 imageBank = true
  value : legal (dst+8) 8 imageBank = true
  byte : Has m (physical dst) 1
  cause : Has m (physical (dst+1)) 1
  ptr : Has m (physical (dst+8)) 8
  second : (physical (dst+1)).toNat = (physical dst).toNat + 1
  last : (physical (dst+8)).toNat = (physical dst).toNat + 8

structure Ready (b : BootConfig) (s : State) (dst a ra : PAddr) : Prop where
  ret : s.regs.get 1 = ra
  even : jumpPc ra = ra
  dest : s.regs.get 10 = dst
  arg : s.regs.get 11 = a
  aligned : a.toNat % 4096 = 0
  pub : Track.Published (Track.region b) s.mem
  out : Output dst s.mem

def Found (m : Memory) (dst a : PAddr) :=
  Read imageBank m dst 1 0 ∧ Read imageBank m (dst+8) 8 (Unused.cursor a)

def Miss (m : Memory) (dst : PAddr) :=
  Read imageBank m dst 1 1 ∧ Read imageBank m (dst+1) 1 4

structure Post (b : BootConfig) (s t : State) (dst a : PAddr) : Prop where
  keeps : ∀ k : BitVec 5, k ∉ [11,12,13] → t.regs.get k = s.regs.get k
  writes : Writes s.mem t.mem (physical dst) 16
  result : (Slot.Frame b a ∧ Found t.mem dst a) ∨ (¬ Slot.Frame b a ∧ Miss t.mem dst)

theorem Post.hit {b : BootConfig} {s t : State} {dst a : PAddr}
    (h : Post b s t dst a) (f : Slot.Frame b a) : Found t.mem dst a :=
  (h.result.resolve_right (fun no => no.1 f)).2

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (b : BootConfig) (s : State) (dst a ra : PAddr) : Binary.Contract GF :=
  Segment.contract cpu entry ra (trace b a) s (fun t => Post b s t dst a)

end M0.Runtime.FrameAllocator.Resolve
