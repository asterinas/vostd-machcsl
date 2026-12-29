import M0.Runtime.Metadata.Borrow.Choose.Code
import M0.Runtime.Metadata.Borrow.Captured.Round
import M0.Runtime.PadIntegral.Spec

/-! The page-aligned low cursor is preferred. If both intervals are
short, the actual high test goes to a shared unlock-and-panic path. -/
namespace M0.Runtime.Metadata.Borrow.Choose
open MachCSL M0.Early M0.Allocator Pools Allocation Iris Iris.BI
open PadIntegral (Read)
open Reserve (Level)

def pool (c : Cursors) : Lane → Cursor
  | .low => c.low
  | .high => c.high

def tailOff : Lane → BitVec 12
  | .low => 48
  | .high => 56

def endOff : Lane → BitVec 12
  | .low => 24
  | .high => 40

def cell (k : Lane) := KA.allocator + (tailOff k).signExtend 64
def bound (k : Lane) := KA.allocator + (endOff k).signExtend 64

def fits (c : Cursor) : Bool := decide (c.tail.toNat + 4096 ≤ c.limit.toNat)

def pick (c : Cursors) : Option Lane :=
  if fits c.low then some .low else if fits c.high then some .high else none

def advance (c : Cursors) : Lane → Cursors
  | .low => ⟨c.low.advance c.low.tail 4096,c.high⟩
  | .high => ⟨c.low,c.high.advance c.high.tail 4096⟩

def dest (l : Level) (c : Cursors) :=
  if (c.step 4096).1.isSome then commitPC l else failurePC

structure Range (m : Memory) (k : Lane) (c : Cursor) : Prop where
  first : Read imageBank m (cell k) 8 c.tail
  stop : Read imageBank m (bound k) 8 c.limit
  aligned : Captured.Round c.tail

structure Ready (s : State) (c : Cursors) : Prop where
  alloc : s.regs.get 21 = KA.allocator
  pad : Read imageBank s.mem (s.regs.get 2+96) 8 4095
  low : Range s.mem .low c.low
  high : Range s.mem .high c.high

def Keeps (r t : RegMap) : Prop :=
  ∀ i : BitVec 5, i ∉ [10,11,12,13] → t.get i = r.get i

structure Post (s t : State) (c : Cursors) : Prop where
  mem : t.mem = s.mem
  keeps : Keeps s.regs t.regs
  slot : ∀ k, pick c = some k → t.regs.get 11 = cell k
  value : ∀ k, pick c = some k → t.regs.get 10 = (pool c k).tail + 4095

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (c : Cursors) (l : Level := .root) : Binary.Contract GF where
  entry := Reserve.lowPC l
  exitPC := dest l c
  code := rowsAt l
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post s t c⌝ ∗ t.own cpu

end M0.Runtime.Metadata.Borrow.Choose
