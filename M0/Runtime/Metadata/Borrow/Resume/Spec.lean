import M0.Runtime.Metadata.Borrow.Resume.Code
import M0.Runtime.Metadata.Borrow.Captured.Args
import M0.Runtime.Metadata.Borrow.Setup.Spec
import M0.Runtime.Metadata.Borrow.Index.Spec
import M0.Runtime.Metadata.Borrow.Lookup.Spec
import M0.Runtime.Metadata.Borrow.Traversal.Spec

/-! After the DFS, load the closure arguments and look up the first
descriptor mapping. Return the range of scanned PTEs to the caller. -/
namespace M0.Runtime.Metadata.Borrow.Resume
open MachCSL M0.Early Allocation Iris
open FrameMeta (metaSP trackedStart)

def Post (b : BootConfig) (s w : State) : Prop :=
  ∃ t u v, Capture.Post s t (Descriptor.pages b) ∧
    Setup.Post t u (metaSP+32) (metaSP+16) ∧
    Index.Post u v (trackedStart b) KA.rootPageTable ∧
    Lookup.Post v w (selectedCursor b).tail 0

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (b : BootConfig) (s : State) : Binary.Contract GF where
  entry := Publish.exitPC
  pre := iprop(s.own cpu ∗ Traversal.ranges)
  code := rows
  exitPC := Lookup.missPC
  post := iprop% ∃ w : State, ⌜Post b s w⌝ ∗ w.own cpu ∗ Traversal.ranges

end M0.Runtime.Metadata.Borrow.Resume
