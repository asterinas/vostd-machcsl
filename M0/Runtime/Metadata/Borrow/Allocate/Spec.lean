import M0.Runtime.Metadata.Borrow.Allocate.Code
import M0.Runtime.Metadata.Borrow.Commit.Spec

/-! The inlined page request finishes at the entry of memset or at
Option::unwrap_failed. Both destinations see an unlocked allocator. -/
namespace M0.Runtime.Metadata.Borrow.Allocate
open MachCSL M0.Early Pools Iris Iris.BI
open Reserve (Level)

abbrev dest := Commit.dest
abbrev Post (s t : State) (c : Cursors) (l : Level := .root) := Commit.Post s t c l

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (c : Cursors) (l : Level := .root) : Binary.Contract GF where
  entry := Reserve.lowPC l
  exitPC := dest c
  code := rowsAt l
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post s t c l⌝ ∗ t.own cpu

end M0.Runtime.Metadata.Borrow.Allocate
