import M0.Runtime.Metadata.Borrow.Commit.Code
import M0.Runtime.Metadata.Borrow.Choose.Spec
import M0.Runtime.Metadata.Borrow.Setup.Spec
import M0.Runtime.Allocation.Memset.Spec

/-! This contract stops at the callee entry. Physical allocation and
the availability of a translation for memset are separate obligations. -/
namespace M0.Runtime.Metadata.Borrow.Commit
open MachCSL M0.Early Pools Allocation Iris Iris.BI
open Reserve (Level)
open Choose (Lane pool pick cell)
open Report (Word alloc)

def dest (c : Cursors) := if (c.step 4096).1.isSome then memsetPC else panicPC
def bumped (m : Memory) (k : Lane) (a : PAddr) := put (physical (cell k)) 8 (a+4096) m
def changePool (m : Memory) (c : Cursors) :=
  put alloc 1 0 (match pick c with
    | some k => bumped m k (pool c k).tail
    | none => m)

structure Ready (s : State) (c : Cursors) : Prop where
  allocator : s.regs.get 21 = KA.allocator
  linear : s.regs.get 23 = Setup.direct
  whole : Whole alloc 4 s.mem
  held : Word s.mem alloc 4 1
  slot : ∀ k, pick c = some k → s.regs.get 11 = cell k
  value : ∀ k, pick c = some k → s.regs.get 10 = (pool c k).tail + 4095
  aligned : ∀ k, Captured.Round (pool c k).tail
  writable : ∀ k, Has s.mem (physical (cell k)) 8

def Keeps (r t : RegMap) : Prop :=
  ∀ i : BitVec 5, i ∉ [1,8,10,11,12,13,27] → t.get i = r.get i

structure Post (s t : State) (c : Cursors) (l : Level := .root) : Prop where
  mem : t.mem = changePool s.mem c
  writes : Writes s.mem t.mem alloc 64
  unlocked : Word t.mem alloc 4 0
  keeps : Keeps s.regs t.regs
  memset : ∀ {a : PAddr}, (c.step 4096).1 = some a → Memset.Args t.regs a (returnPC l) 4096
  page : ∀ {a : PAddr}, (c.step 4096).1 = some a →
    t.regs.get 8 = direct a ∧ t.regs.get 27 = a
  panic : (c.step 4096).1 = none → t.regs.get 1 = unreachablePC ∧ t.regs.get 10 = location

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (c : Cursors) (l : Level := .root) : Binary.Contract GF where
  entry := Choose.dest l c
  exitPC := dest c
  code := rowsAt l
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post s t c l⌝ ∗ t.own cpu

end M0.Runtime.Metadata.Borrow.Commit
