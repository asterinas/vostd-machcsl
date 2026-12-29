import M0.Runtime.Kspace.Pool.Miss.Code
import M0.Runtime.Metadata.Scan.Route

/-! An order-three allocation probes its own list first, then walks
the larger orders. Each instruction window is owned once, including
the six instructions visited at each iteration. -/
namespace M0.Runtime.Kspace.Pool.Miss.Search
open MachCSL M0.Early Metadata Iris

def entry := rv_pc% KA.localAllocChunk [141]
def loopPC := rv_pc% KA.localAllocChunk [153]
def exitPC := rv_pc% KA.localAllocChunk [159]
def beginSearch := rv_sites% KA.poolMissSnapshot [entry,loopPC]
def probe := rv_sites% KA.poolMissSnapshot [loopPC,exitPC]
def sites := beginSearch ++ probe
def rows := code sites

theorem size : rows.length = 18 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

structure Ready (s : State) : Prop where
  order : s.regs.get 9 = 3
  pool : s.regs.get 10 = KA.localPool + 8
  empty : Empty s.mem

structure Post (s t : State) : Prop where
  mem : t.mem = s.mem
  ra : t.regs.get 1 = s.regs.get 1
  sp : t.regs.get 2 = s.regs.get 2
  gp : t.regs.get 3 = s.regs.get 3
  s3 : t.regs.get 19 = s.regs.get 19
  keeps : ∀ k : BitVec 5, k ∉ [11,12,13,14,18] → t.regs.get k = s.regs.get k

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) : Binary.Contract GF :=
  Borrow.Segment.contract cpu entry exitPC sites s (Post s)

end M0.Runtime.Kspace.Pool.Miss.Search
