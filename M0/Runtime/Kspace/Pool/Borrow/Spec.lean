import M0.Runtime.Kspace.Pool.Code
import M0.Runtime.Metadata.Borrow.Segment.Contract

/-! Acquire the CPU-local pool for an eight-page refill. The borrow
must be free. The previous stack tag and all other bytes are arbitrary. -/
namespace M0.Runtime.Kspace.Pool.Borrow
open MachCSL M0.Early Allocation Metadata.Borrow Iris
open Report (Word)

def entry := rv_pc% KA.poolAlloc [17]
def exitPC := rv_pc% KA.poolAlloc [29]
def sites := rv_sites% KA.poolSnapshot [entry,exitPC]
def rows := code sites

theorem size : rows.length = 12 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

structure Ready (s : State) (base : PAddr := stack) : Prop where
  sp : s.regs.get 2 = base
  size : s.regs.get 8 = 32768
  pool : s.regs.get 21 = KA.localPool
  free : Word s.mem borrowPA 8 0
  tag : Has s.mem (physical (base + 8)) 1

structure Post (s t : State) (base : PAddr := stack) : Prop where
  sp : t.regs.get 2 = base
  size : t.regs.get 8 = 32768
  pool : t.regs.get 21 = KA.localPool
  gp : t.regs.get 3 = s.regs.get 3
  alignment : t.regs.get 10 = s.regs.get 10
  a1 : t.regs.get 11 = 64
  a2 : t.regs.get 12 = 64
  a3 : t.regs.get 13 = 7
  held : Word t.mem borrowPA 8 (-1)
  tag : Word t.mem (physical (base + 8)) 1 2
  keeps : ∀ k : BitVec 5, k ∉ [11,12,13] → t.regs.get k = s.regs.get k
  shape : Shape s.mem t.mem
  writes : ∃ m, Writes s.mem m borrowPA 8 ∧ Writes m t.mem (physical (base + 8)) 1
  keep : ∀ {a n v}, Word s.mem a n v → apart borrowPA 8 a n → apart (physical (base + 8)) 1 a n → Word t.mem a n v

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) : Binary.Contract GF :=
  Segment.contract cpu entry exitPC sites s (Post s ·)

end M0.Runtime.Kspace.Pool.Borrow
