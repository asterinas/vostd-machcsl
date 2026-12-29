import M0.Runtime.Metadata.Borrow.Lookup.Code
import M0.Runtime.Metadata.Borrow.Segment.Cell

/-! Read one root PTE and the physical descriptor base. The test of the
valid bit decides between an allocation and descent through a live entry. -/
namespace M0.Runtime.Metadata.Borrow.Lookup
open MachCSL M0.Early Allocation Iris
open PadIntegral (Read)

def dest (pte : PAddr) := if pte &&& 1 != 0 then hitPC else missPC

def result (r : RegMap) (base pte : PAddr) :=
  ((r.set 10 pte).set 24 base).set 11 (pte &&& 1)

structure Ready (s : State) (ptr base pa : PAddr) : Prop where
  access : legal (s.regs.get 26) 8 imageBank = true
  addr : physical (s.regs.get 26) = pa
  slot : Read imageBank s.mem (s.regs.get 2+72) 8 ptr
  basePtr : Read imageBank s.mem ptr 8 base
  frame : apart pa 8 (physical (s.regs.get 2+72)) 8
  field : apart pa 8 (physical ptr) 8

structure Post (s t : State) (base pte : PAddr) : Prop where
  regs : t.regs = result s.regs base pte
  mem : t.mem = s.mem
  cursor : t.regs.get 26 = s.regs.get 26
  page : t.regs.get 24 = base
  word : t.regs.get 10 = pte

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (base pa : PAddr) (pte : PAddr := 0) : Binary.Contract GF :=
  Segment.Cell.contract cpu Index.loadPC (dest pte) sites s pa pte pte (fun t => Post s t base pte)

end M0.Runtime.Metadata.Borrow.Lookup
