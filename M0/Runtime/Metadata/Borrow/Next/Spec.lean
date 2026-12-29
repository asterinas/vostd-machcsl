import M0.Runtime.Metadata.Borrow.Leaf.Link
import M0.Runtime.Metadata.Borrow.Lookup.Link
import M0.Runtime.Metadata.Borrow.Next.Core

/-! Loop header before the existing descriptor index calculation.
Only registers live across the back edge are required. The target,
physical addend and source base are recalculated by Index and Lookup. -/
namespace M0.Runtime.Metadata.Borrow.Next
open MachCSL M0.Early M0.Mapped Pools
open Allocation (Plan Page Fields imageBank metaFrame)
open FrameMeta (metaSP trackedStart)
open Unwind (rootSP)
open Iris Iris.BI

def rows := Index.rows ++ Lookup.rows

structure Post (b : BootConfig) (c : Cursors) (s t : State) (i root : PAddr) : Prop where
  mem : t.mem = s.mem
  live : Captured.Live b c t i
  input : t.regs.get 10 = Encode.encoded root 0

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (b : BootConfig) (c : Cursors) (s : State) (i root : PAddr) : Binary.Contract GF :=
  let pte := bytesPointsTo (GF := GF) Lookup.rootPA 8 (DFrac.own 1) (Encode.encoded root 0)
  { entry := Setup.loopPC
    exitPC := Lookup.hitPC
    code := rows
    pre := iprop(s.own cpu ∗ pte)
    post := iprop(∃ t : State, ⌜Post b c s t i root⌝ ∗ t.own cpu ∗ pte) }

end M0.Runtime.Metadata.Borrow.Next
