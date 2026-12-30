import M0.Runtime.Kspace.Cache.Batch.Code
import M0.Runtime.Kspace.Cache.Seed
import M0.Runtime.Kspace.Cache.Enter.Spec
import M0.Runtime.Metadata.Steps
import M0.Runtime.Metadata.Scan.Route

/-! Fulfilling one page from an eight-page request leaves seven
pages in descending address order. A failed request drops the borrow
without inspecting the payload. No assumption is made about unused
slot contents. The layout may be placed at any legal cache base. -/
namespace M0.Runtime.Kspace.Cache.Batch
open MachCSL M0.Early Allocation Metadata Metadata.Borrow Iris
open Report (Word)

def count (base : PAddr) := base + 104
def value (a : PAddr) (i : Fin 7) := BitVec.ofNat 64 (4096 * (7 - i.val)) + a

def head (base a : PAddr) : Stores :=
  [(pageVA base 0,value a 0),(pageVA base 1,value a 1),
   (pageVA base 2,value a 2),(pageVA base 3,value a 3)]

def tail (base a : PAddr) : Stores :=
  [(pageVA base 4,value a 4),(pageVA base 5,value a 5),(pageVA base 6,value a 6)]

def cells (base a : PAddr) := head base a ++ tail base a ++ [(count base,7)]
def released (base a : PAddr) (hit : Bool) : Stores :=
  (if hit then cells base a else []) ++ [(base,0)]

structure Layout (base : PAddr) : Prop where
  legal : ∀ v ∈ (released base 0 true).map Prod.fst, Early.legal v 8 imageBank = true
  bounds : ∀ v ∈ (released base 0 true).map Prod.fst,
    (physical base).toNat ≤ (physical v).toNat ∧ (physical v).toNat+8 ≤ (physical base).toNat + 112
  apart : ((released base 0 true).map Prod.fst).Pairwise disjoint

structure Ready (s : State) (base a : PAddr) (hit : Bool) : Prop where
  ptr : s.regs.get 18 = base
  page : s.regs.get 19 = 4096
  tag : s.regs.get 10 = if hit then 1 else 0
  payload : s.regs.get 11 = a
  borrow : Word s.mem (physical base) 8 (-1)
  empty : Word s.mem (physical (count base)) 8 0
  slots : hit = true → ∀ i, Has s.mem (physical (pageVA base i)) 8
  layout : Layout base

structure Post (s t : State) (base a : PAddr) (hit : Bool) : Prop where
  tag : t.regs.get 10 = if hit then 1 else 0
  payload : t.regs.get 11 = a
  keeps : ∀ k : BitVec 5, k ∉ [10,12,13,14,19] → t.regs.get k = s.regs.get k
  borrow : Word t.mem (physical base) 8 0
  size : Word t.mem (physical (count base)) 8 (if hit then 7 else 0)
  slots : hit = true → ∀ i, Word t.mem (physical (pageVA base i)) 8 (value a i)
  writes : Writes s.mem t.mem (physical base) 112
  unchanged : hit = false → Writes s.mem t.mem (physical base) 8

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (base a : PAddr) (hit : Bool) : Binary.Contract GF :=
  Segment.contract cpu entry (exitPC hit) sites s (fun t => Post s t base a hit)

end M0.Runtime.Kspace.Cache.Batch
