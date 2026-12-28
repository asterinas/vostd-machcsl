import M0.Boot.Paging.Pointer
import M0.Runtime.Metadata.Borrow.Writeback.Code
import M0.Runtime.Metadata.Borrow.Unwind.Root

/-! Return from the recursive walk with both marked PTEs owned by
the new mapping token. The last empty slot is lent only for the load. -/
namespace M0.Runtime.Metadata.Borrow.Writeback
open MachCSL M0.Early M0.Mapped Iris Iris.BI

structure Post (s x : State) : Prop where
  trace : ∃ t q w, Traversal.AtStore s t ∧ Unwind.Post s t q ∧
    Unwind.RootCall s q w ∧ Unwind.Complete s w x
  sp : x.regs.get 2 = s.regs.get 2
  ret : x.regs.get 1 = Root.returnPC
  saved : ∀ item ∈ Walk.callee, x.regs.get item.1 = s.regs.get item.1
  space : Walk.StackSpace x.mem

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

abbrev lastEntry : IProp GF := bytesPointsTo (KA.bootL3+0xff8) 8 (DFrac.own 1) 0

def contract (cpu : CPU) (s : State) : Binary.Contract GF where
  entry := Root.dfsPC
  exitPC := Root.returnPC
  code := allRows
  pre := iprop(s.own cpu ∗ Traversal.tables ∗ lastEntry)
  post := iprop% ∃ x : State, ⌜Post s x⌝ ∗ x.own cpu ∗ Traversal.tables ∗ lastEntry

end M0.Runtime.Metadata.Borrow.Writeback
