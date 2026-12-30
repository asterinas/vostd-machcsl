import M0.Runtime.Kspace.Pool.LocalInsert.Front
import M0.Runtime.FrameAllocator.Insertion.Lookup

/-! The local 18-order monomorphization branches directly from
order 17 to insertion and probes the XOR buddy at smaller orders. -/
namespace M0.Runtime.Kspace.Pool.LocalInsert
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Metadata Metadata.Borrow FrameAllocator
open FrameAllocator.Insertion

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

def test := rv_sites% KA.poolLocalSnapshot [rv_pc% KA.localInsertChunk [44],rv_pc% KA.localInsertChunk [45]]
def rank := rv_sites% KA.poolLocalSnapshot [rv_pc% KA.localInsertChunk [234],rv_pc% KA.localInsertChunk [236]]
def selectPool := rv_sites% KA.poolLocalSnapshot [rv_pc% KA.localInsertChunk [236],rv_pc% KA.localInsertChunk [239]]
def maximal := test ++ rank
def selectSites (k : Nat) := if k = 0 then test else maximal ++ selectPool

def inspect : Inspect.Code where
  locate := rv_sites% KA.poolLocalSnapshot [rv_pc% KA.localInsertChunk [45],rv_pc% KA.localInsertChunk [54]]
  status := rv_sites% KA.poolLocalSnapshot [rv_pc% KA.localInsertChunk [54],rv_pc% KA.localInsertChunk [56]]
  ptr := rv_sites% KA.poolLocalSnapshot [rv_pc% KA.localInsertChunk [56],rv_pc% KA.localInsertChunk [57]]
  tag := rv_row% KA.poolLocalSnapshot [rv_pc% KA.localInsertChunk [57]]
  check := rv_sites% KA.poolLocalSnapshot [rv_pc% KA.localInsertChunk [58],rv_pc% KA.localInsertChunk [60]]

theorem linked : Inspect.Linked entry inspect := by
  constructor <;> first | kernel_rfl | decide +kernel

namespace Select

def rankPC := rv_pc% KA.localInsertChunk [234]
def selectPC := rv_pc% KA.localInsertChunk [236]
def start := entry+120
def locate := entry+124
def exitPC := entry+288

structure Inputs (s : State) (base : PAddr) (k : Nat) : Prop where
  order : s.regs.get 18 = BitVec.ofNat 64 k
  pool : s.regs.get 8 = base
  set : s.regs.get 27 = base
  small : k < 18

variable {s : State} {base : PAddr} {k : Nat}

def localRank : Rank.Code := ⟨start,rankPC,selectPC,locate,exitPC,17,false,test,rank,selectPool⟩

theorem rankLinked : Rank.Linked localRank := by
  constructor <;> first | kernel_rfl | decide +kernel

theorem inputs (h : Inputs s base k) : Rank.Inputs s base k localRank.top :=
  ⟨h.order,h.pool,h.set,h.small⟩

end Select
end M0.Runtime.Kspace.Pool.LocalInsert
