import M0.Code.TableAllocFailureImage
import M0.Runtime.Kspace.Table.AllocEntry.Spec
import M0.Runtime.Kspace.Table.Dispatch.Spec

/-! A failed allocation reaches Rust's Result::unwrap_failed. It does
not produce an Option result for the parent table loop. No allocator,
caller PC, stack or page contents are fixed by this branch. -/
namespace M0.Runtime.Kspace.Table.AllocEntry.Failure
open MachCSL M0.Early Allocation Metadata Metadata.Borrow Iris

def test := rv_sites% KA.tableAllocEntrySnapshot [allocReturn,rv_pc% KA.tableAllocEntry [32]]
def panic := rv_sites% KA.tableAllocFailureSnapshot [past,rv_pc% KA.tableAllocEntry [109]]
def sites := test ++ panic
def rows := code sites
def extra := code panic
def message := past + 0x26220
def location := (rv_pc% KA.tableAllocEntry [102]) + 0x26244
def returnPC := rv_pc% KA.tableAllocEntry [109]

theorem size : rows.length = 10 ∧ extra.length = 8 ∧
    ((AllocEntry.rows ++ extra).map Prod.fst).Nodup := by decide +kernel

structure Post (s t : State) : Prop extends Table.Dispatch.Post s t false where
  text : t.regs.get 10 = message
  site : t.regs.get 13 = location
  link : t.regs.get 1 = returnPC

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) : Binary.Contract GF :=
  Segment.contract cpu allocReturn KA.allocFailure sites s (Post s)

end M0.Runtime.Kspace.Table.AllocEntry.Failure
