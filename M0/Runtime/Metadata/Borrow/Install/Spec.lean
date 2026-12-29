import M0.Runtime.Metadata.Borrow.Install.Code
import M0.Runtime.Metadata.Borrow.Pack.Spec
import M0.Runtime.Metadata.Borrow.Unwind.Spec
import M0.Runtime.Metadata.Borrow.Segment.Cell

/-! A missing parent entry becomes a pointer to the cleared child page.
The entry is a separate resource. Ordinary spans change only in the
caller argument area and the two spills below SP. -/
namespace M0.Runtime.Metadata.Borrow.Install
open MachCSL LeanRV64D M0.Early Allocation Iris Iris.BI
open Reserve (Level)
open Unwind (rootSP)

structure Ready (bank : RamBank) (s : State) (a pa : PAddr) : Prop where
  kind : s.regs.get 25 = 1
  page : s.regs.get 27 = a
  sp : s.regs.get 2 = rootSP
  space : Walk.StackSpace s.mem
  check : Encode.guardMask &&& a = 0
  access : legal (s.regs.get 26) 8 bank = true
  addr : physical (s.regs.get 26) = pa

structure Post (s t : State) (a : PAddr) : Prop where
  value : t.regs.get 10 = Encode.encoded a 0
  keeps : ∀ i : BitVec 5, i ∉ [1,10,11,12] → t.regs.get i = s.regs.get i
  space : Walk.StackSpace t.mem
  sp : t.regs.get 2 = rootSP
  trace : ∃ m, Writes s.mem m (physical (rootSP+104)) 16 ∧
    Writes m t.mem (physical (rootSP+(-16))) 16

theorem Post.keep {s t : State} {a p : PAddr} {n : Nat} {x : BitVec (8*n)}
    (done : Post s t a) (h : Report.Word s.mem p n x)
    (arg : apart (physical (rootSP+104)) 16 p n := by decide +kernel)
    (scratch : apart (physical (rootSP+(-16))) 16 p n := by decide +kernel) :
    Report.Word t.mem p n x := by
  obtain ⟨_,first,last⟩ := done.trace
  exact last.keep (first.keep h arg) scratch

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (a pa : PAddr) (l : Level := .root) : Binary.Contract GF where
  entry := Commit.returnPC l
  exitPC := exitPC l
  code := rowsAt l
  pre := iprop(s.own cpu ∗ bytesPointsTo pa 8 (DFrac.own 1) 0)
  post := iprop(∃ t : State, ⌜Post s t a⌝ ∗ t.own cpu ∗
    bytesPointsTo pa 8 (DFrac.own 1) (Encode.encoded a 0))

end M0.Runtime.Metadata.Borrow.Install
