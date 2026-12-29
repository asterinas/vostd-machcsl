import M0.Runtime.Metadata.Borrow.Traversal.Code
import M0.Runtime.Metadata.Borrow.Walk.LevelTwo
import M0.Runtime.Metadata.Borrow.Update.Spec

/-! The bootstrap DFS consumes a live root frame, stack space and
the PTE ranges it reads. The caller retains all other RAM. -/
namespace M0.Runtime.Metadata.Borrow.Traversal
open MachCSL LeanRV64D M0.Early M0.Mapped
open Rust.PostFdt (words)
open Iris Iris.BI

structure Post (s t : State) : Prop where
  args : Update.Args t
  stack : Walk.StackSpace t.mem
  sp : t.regs.get 2 = FrameMeta.metaSP + (-224) + (-96) + (-96)
  trace : ∃ z u v y w out, Walk.Post s z ∧ Dive.Post z u ∧ Walk.Post u v ∧
    Dive.Second v y ∧ Walk.Post y w ∧ Finish.Post y.regs (Skip.advance (Walk.atLast w) 0) out ∧
    Update.Post out t

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def ranges (second : Nat → PAddr := Skip.empty) : IProp GF :=
  iprop(words Skip.base Skip.count Skip.empty ∗ words Skip.secondBase Skip.secondCount second ∗
    words KA.bootL3 Walk.childCount Skip.empty ∗
    words KA.bootL2 1 Skip.empty ∗ words (KA.bootL2+16) 509 Skip.empty ∗
    bytesPointsTo (KA.bootL2+0xff8) 8 (DFrac.own 1) 0)

def tables : IProp GF :=
  iprop(bytesPointsTo KA.rootPageTable 8 (DFrac.own 1) (bootLeaf 0) ∗ ranges)

end M0.Runtime.Metadata.Borrow.Traversal
