import M0.Runtime.Kspace.Pool.Save.Code
import M0.Runtime.Metadata.Callee.Frame
import M0.Runtime.Metadata.Borrow.Segment.Contract

/-! Save the return address and s0 through s6. Keep the incoming
alignment in a0 and move the requested byte count from a1 to s0.
The caller owns the whole stack, including the new pool frame. -/
namespace M0.Runtime.Kspace.Pool.Save
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator Iris

def frameSize := (-frameShift : PAddr).toNat
def slots := (Callee.Frame.slots (-frameShift)).take 8
def spills (r : RegMap) := assignments (r.set 2 Pool.stack) slots

structure Ready (s : State) : Prop where
  sp : s.regs.get 2 = Next.allocSP
  gp : s.regs.get 3 = KA.cpuLocal
  framed : Framed s.mem

structure Post (s t : State) : Prop where
  sp : t.regs.get 2 = Pool.stack
  gp : t.regs.get 3 = KA.cpuLocal
  alignment : t.regs.get 10 = s.regs.get 10
  bytes : t.regs.get 8 = s.regs.get 11
  pool : t.regs.get 21 = KA.localPool
  keeps : ∀ k : BitVec 5, k ∉ [2,8,11,12,21] → t.regs.get k = s.regs.get k
  saved : ∀ x ∈ spills s.regs, Report.Word t.mem (physical x.1) 8 x.2
  writes : Writes s.mem t.mem (physical Pool.stack) frameSize

theorem Post.framed {s t : State} (h : Post s t) (g : Framed s.mem) : Framed t.mem :=
  g.keep h.writes.toShape

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) : Binary.Contract GF :=
  Segment.contract cpu entry exitPC sites s (Post s)

end M0.Runtime.Kspace.Pool.Save
