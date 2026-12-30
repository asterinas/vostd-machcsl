import M0.Runtime.Kspace.Cache.Batch.Code
import M0.Runtime.Kspace.Next.Spec
import M0.Runtime.Metadata.Borrow.Finish.Proof

/-! The page allocator leaves interrupts disabled if its caller did.
The saved frame provides all five restored registers and the return
address. The result pair may encode either success or failure. -/
namespace M0.Runtime.Kspace.Cache.Restore
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow Iris
open PadIntegral (Read)
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 1600000

def entry := Batch.checkPC
def popPC := rv_pc% KA.frameAlloc [164]
def check := rv_sites% KA.poolCacheSnapshot [entry,rv_pc% KA.frameAlloc [162]]
def pop := rv_sites% KA.poolCacheSnapshot [popPC,rv_pc% KA.frameAlloc [171]]
def sites := check ++ pop
def rows := code sites
def exitPC (r : RegMap) := jumpPc (r.get 1)

theorem size : rows.length = 8 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

def Saved (r : RegMap) (sp : PAddr) (m : Memory) :=
  ∀ x ∈ Next.allocSave, Read imageBank m (sp+x.2.signExtend 64) 8 (r.get x.1)

structure Ready (r : RegMap) (s : State) : Prop where
  sp : s.regs.get 2 + 48 = r.get 2
  off : s.regs.get 9 = 0
  saved : Saved r (s.regs.get 2) s.mem

structure Post (r : RegMap) (s t : State) : Prop where
  regs : ∀ k ∈ [1,2,8,9,18,19], t.regs.get k = r.get k
  keeps : ∀ k : BitVec 5, k ∉ [1,2,8,9,18,19] → t.regs.get k = s.regs.get k
  mem : t.mem = s.mem

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (r : RegMap) (s : State) : Binary.Contract GF :=
  Segment.contract cpu entry (exitPC r) sites s (Post r s)

end M0.Runtime.Kspace.Cache.Restore
