import M0.Runtime.FrameAllocator.Difference

/-! Each low piece contributes at most two high pieces. During
iteration the next position is encoded by the side just consumed,
with a zero register indicating that neither side was visited yet. -/
namespace M0.Runtime.FrameAllocator
open MachCSL Metadata
open Scan (Side Interval)

def position : Option Side → PAddr
  | none => 0
  | some k => k.index

def Pair.poll (p : Pair) : Option Side → Option Side
  | none => p.select
  | some .left => if p.right.nonempty then some .right else none
  | some .right => none

namespace Iterator

structure Item where
  outer : Side
  inner : Side
  deriving DecidableEq

def nested (p : Pair) (d : Interval) (k : Side) := cut (p.get k) d

def piece (p : Pair) (d : Interval) (x : Item) :=
  (nested p d x.outer).get x.inner

def row (p : Pair) (d : Interval) (k : Side) :=
  if (p.get k).nonempty then ((nested p d k).select.map (Item.mk k)) else none

def seek (p : Pair) (d : Interval) : Option Side → Option Item
  | none => (row p d .left).or (row p d .right)
  | some .left => row p d .right
  | some .right => none

def successor (p : Pair) (d : Interval) (x : Item) :=
  (((nested p d x.outer).poll (some x.inner)).map (Item.mk x.outer)).or
    (seek p d (some x.outer))

variable {p : Pair} {i : Option Side} {k : Side}

theorem miss (d : Interval) (h : p.poll i = none) : seek p d i = none := by
  cases i with
  | none =>
    simp only [Pair.poll,Pair.select] at h
    split at h
    · contradiction
    split at h
    · contradiction
    simp [seek,row,Pair.get, *]
  | some side =>
    cases side
    · simp only [Pair.poll] at h
      split at h
      · contradiction
      simp [seek,row,Pair.get, *]
    rfl

theorem hit (d : Interval) (h : p.poll i = some k) :
    seek p d i = ((nested p d k).select.map (Item.mk k)).or (seek p d (some k)) := by
  cases i with
  | none =>
    simp only [Pair.poll,Pair.select] at h
    split at h
    · cases Option.some.inj h
      simp [seek,row,Pair.get, *]
    split at h
    · cases Option.some.inj h
      simp [seek,row,Pair.get, *]
    contradiction
  | some side =>
    cases side
    · simp only [Pair.poll] at h
      split at h
      · cases Option.some.inj h
        simp [seek,row,Pair.get, *]
      contradiction
    contradiction

def rank : Option Side → Nat
  | none => 2
  | some .left => 1
  | some .right => 0

theorem progress (h : p.poll i = some k) : rank (some k) < rank i := by
  cases i with
  | none => cases k <;> decide
  | some side =>
    cases side
    · simp only [Pair.poll] at h
      split at h
      · cases Option.some.inj h
        decide
      contradiction
    contradiction

theorem polled (h : p.poll i = some k) : (p.get k).nonempty = true := by
  cases i with
  | none => exact Pair.found h
  | some side =>
    cases side
    · simp only [Pair.poll] at h
      split at h
      · cases Option.some.inj h
        exact ‹p.right.nonempty = true›
      contradiction
    contradiction

end Iterator
end M0.Runtime.FrameAllocator
