import M0.Runtime.Metadata.Track.Spec

/-! Each pool contributes at most two intervals outside the descriptor
allocation. The machine checks the left difference first, then the
right difference, and only then switches pools. -/
namespace M0.Runtime.Metadata.Scan
open MachCSL Pools FrameMeta Allocation

inductive Pool where
  | low
  | high
  deriving DecidableEq

inductive Side where
  | left
  | right
  deriving DecidableEq

structure Item where
  pool : Pool
  side : Side
  deriving DecidableEq

def Pool.offset : Pool → PAddr
  | .low => 0
  | .high => 16

def Pool.index (k : Pool) := metaSP + 56 + k.offset
def Pool.next (k : Pool) := k.offset + 16
def Pool.countdown (k : Pool) := -16 - k.offset

def Side.index : Side → PAddr
  | .left => 1
  | .right => 2

structure Interval where
  lo : PAddr
  hi : PAddr

def Interval.nonempty (x : Interval) := x.lo.ult x.hi
def Interval.contains (x : Interval) (v : PAddr) : Prop := x.lo ≤ v ∧ v < x.hi

namespace Interval

/-- Split x around the excluded range d. Empty pieces are allowed. -/
def before (x d : Interval) : Interval :=
  ⟨x.lo,if x.hi.ult d.lo then x.hi else d.lo⟩

def after (x d : Interval) : Interval :=
  ⟨if d.hi.ult x.lo then x.lo else d.hi,x.hi⟩

theorem difference (x d : Interval) (v : PAddr) :
    ((x.before d).contains v ∨ (x.after d).contains v) ↔
      x.contains v ∧ ¬d.contains v := by
  simp only [before,after,contains,BitVec.ult_eq_decide,decide_eq_true_eq]
  split <;> split <;> simp only [BitVec.lt_def,BitVec.le_def] <;> omega

theorem disjoint (x d : Interval) (ordered : d.lo ≤ d.hi) (v : PAddr) :
    (x.before d).contains v → ¬(x.after d).contains v := by
  rw [BitVec.le_def] at ordered
  simp only [before,after,contains,BitVec.ult_eq_decide,decide_eq_true_eq]
  split <;> split <;> simp only [BitVec.lt_def,BitVec.le_def] <;> omega

end Interval

structure Model where
  d : Track.Region
  arena : Arena
  low : PAddr
  high : PAddr

def model (b : BootConfig) (c : Cursors) : Model :=
  ⟨Track.region b,b,c.low.tail,c.high.tail⟩

namespace Model

def used (m : Model) : Pool → Interval
  | .low => ⟨m.arena.lowBase,m.low⟩
  | .high => ⟨m.arena.highBase,m.high⟩

def left (m : Model) (k : Pool) : Interval :=
  let x := m.used k
  ⟨x.lo,if x.hi.ult m.d.base then x.hi else m.d.base⟩

def right (m : Model) (k : Pool) : Interval :=
  let x := m.used k
  ⟨if m.d.stop.ult x.lo then x.lo else m.d.stop,x.hi⟩

def piece (m : Model) (i : Item) : Interval :=
  match i.side with
  | .left => m.left i.pool
  | .right => m.right i.pool

def select (m : Model) (k : Pool) : Option Item :=
  if (m.left k).nonempty then some ⟨k,.left⟩
  else if (m.right k).nonempty then some ⟨k,.right⟩
  else none

def first (m : Model) : Option Item :=
  (m.select .low).or (m.select .high)

def afterPool (m : Model) : Pool → Option Item
  | .low => m.select .high
  | .high => none

def successor (m : Model) (i : Item) : Option Item :=
  if i.side = .left ∧ (m.right i.pool).nonempty then some ⟨i.pool,.right⟩
  else m.afterPool i.pool

/-- The two pieces are exactly the original half-open interval minus
the page-rounded descriptor allocation, including either empty case. -/
theorem difference (m : Model) (k : Pool) (v : PAddr) :
    ((m.left k).contains v ∨ (m.right k).contains v) ↔
      (m.used k).contains v ∧ ¬ (m.d.base ≤ v ∧ v < m.d.stop) :=
  Interval.difference (m.used k) ⟨m.d.base,m.d.stop⟩ v

theorem disjoint (m : Model) (ordered : m.d.base ≤ m.d.stop) (k : Pool) (v : PAddr) :
    (m.left k).contains v → ¬(m.right k).contains v :=
  Interval.disjoint (m.used k) ⟨m.d.base,m.d.stop⟩ ordered v

theorem found {m : Model} {k : Pool} {i : Item} (hit : m.select k = some i) :
    i.pool = k ∧ (m.piece i).nonempty = true := by
  unfold select at hit
  split at hit
  · cases Option.some.inj hit
    exact ⟨rfl,by assumption⟩
  split at hit
  · cases Option.some.inj hit
    exact ⟨rfl,by assumption⟩
  contradiction

end Model
end M0.Runtime.Metadata.Scan
