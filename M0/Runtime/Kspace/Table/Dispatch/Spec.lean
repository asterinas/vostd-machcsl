import M0.Code.TableImage
import M0.Runtime.Kspace.Next.Spec
import M0.Runtime.Kspace.Pool.Borrow.Spec

/-! Decode the allocator result in the table constructor. The tags,
caller SP and payload are independent of the allocator implementation.
Failure stops at the call into Rust's panic machinery. -/
namespace M0.Runtime.Kspace.Table.Dispatch
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

def entry := Next.allocReturn
def okPC := rv_pc% KA.newKernelTable [20]
def errPC := rv_pc% KA.newKernelTable [100]
def returnPC := rv_pc% KA.newKernelTable [25]
def exitPC (hit : Bool) := if hit then KA.tableClaim else KA.allocFailure

def test := rv_sites% KA.tableSnapshot [entry,okPC]
def claim := rv_sites% KA.tableSnapshot [okPC,returnPC]
def failure := rv_sites% KA.tableSnapshot [errPC,rv_pc% KA.newKernelTable [108]]
def sites (hit : Bool) := test ++ (if hit then claim else failure)
def rows := code test ++ code claim ++ code failure

def level4 : PAddr := 0x04000000

structure Post (s t : State) (hit : Bool) : Prop where
  mem : t.mem = s.mem
  keeps : ∀ k : BitVec 5, k ∉ [1,10,11,12,13] → t.regs.get k = s.regs.get k
  args : hit = true → t.regs.get 10 = s.regs.get 2 + 8 ∧
    t.regs.get 11 = s.regs.get 11 ∧ t.regs.get 12 = level4 ∧
    t.regs.get 13 = 0 ∧ t.regs.get 1 = returnPC
  error : hit = false → t.regs.get 11 = 36 ∧ t.regs.get 12 = 1

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (hit : Bool) : Binary.Contract GF :=
  Segment.contract cpu entry (exitPC hit) (sites hit) s (Post s · hit)

end M0.Runtime.Kspace.Table.Dispatch
