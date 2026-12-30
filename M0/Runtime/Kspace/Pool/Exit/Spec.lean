import M0.Runtime.Kspace.Pool.Return.Spec

/-! Resume an allocation after balancing. The result may be a failure.
The count is the amount *after* any transfers, distinct from the
initial allocation debit. The caller frame determines the return PC. -/
namespace M0.Runtime.Kspace.Pool.Exit
open MachCSL M0.Early Allocation Metadata.Borrow FrameAllocator Iris
open Report (Word)

def entry := Release.entry
def rows := Release.rows ++ Return.rows

structure Ready (r : RegMap) (s : State) (total : PAddr) : Prop where
  release : Release.Ready s Buddy.base total
  restore : Return.Ready r s KA.localPool
  sp : s.regs.get 2 = Pool.stack

structure Post (r : RegMap) (s t : State) (total : PAddr) : Prop where
  trace : ∃ u, Release.Post s u Buddy.base total ∧ Return.Post r u t KA.localPool

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (r : RegMap) (s : State) (total : PAddr) : Binary.Contract GF where
  entry := entry
  exitPC := Return.exitPC r
  code := rows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post r s t total⌝ ∗ t.own cpu

end M0.Runtime.Kspace.Pool.Exit
