import M0.Memory.Regions.Geometry
import M0.Runtime.Early.Word
import M0.Code.Block

/-! Normalized memory areas can have gaps and any number of reservations.
The scan starts after the first tracked record has seeded the accumulator.
A tag pointer addresses byte 16 of a 24-byte record. -/
namespace M0.FrameMeta.Extrema
open MachCSL M0.Early M0.Mapped M0.Regions.Normalize M0.Runtime Iris Iris.BI

/-- These are the four bits set by the kernel's exclusion mask 0x4b.
The allocator's usable tag (8) is a stricter requirement. -/
def tracked (t : BitVec 8) := t != 0 && t != 1 && t != 3 && t != 6

def validEntry (x : Region) :=
  0 < x.size.toNat ∧ x.start.toNat % 4096 = 0 ∧ x.size.toNat % 4096 = 0 ∧ x.stop < 2^64

structure Table (xs : List Region) : Prop where
  entries : ∀ x ∈ xs, validEntry x
  order : xs.Pairwise fun a b => a.stop ≤ b.start.toNat

def usable (xs : List Region) (p : Nat) := ∃ x ∈ xs, x.tag = 8 ∧ x.contains p

def upper (acc : Nat) : List Region → Nat
  | [] => acc
  | x :: xs => upper (if tracked x.tag then x.stop else acc) xs

/-- Assumptions at a loop head. The initialized bounds describe the
already visited records, all of which precede the remaining ones. -/
structure Bounds (lo hi : Nat) (xs : List Region) : Prop where
  nonempty : lo < hi
  fits : hi < 2^64
  before : ∀ x ∈ xs, hi ≤ x.start.toNat
  table : Table xs

structure Field (bank : RamBank) (m : Memory) (a : PAddr) (n : Nat) (w : BitVec (8*n)) : Prop where
  legal : Early.legal a n bank = true
  value : Report.Word m (physical a) n w

structure Row (bank : RamBank) (m : Memory) (p : PAddr) (x : Region) : Prop where
  tag : Field bank m p 1 x.tag
  start : Field bank m (p-16) 8 x.start
  size : Field bank m (p-8) 8 x.size

def Rows (bank : RamBank) (m : Memory) (p : PAddr) : List Region → Prop
  | [] => True
  | x :: xs => Row bank m p x ∧ Rows bank m (p+24) xs

def limit (p : PAddr) (xs : List Region) := p + BitVec.ofNat 64 (24 * xs.length)

inductive Pass where | low | high
  deriving DecidableEq

def Pass.result (a : Pass) (hi : Nat) (xs : List Region) :=
  match a with
  | .low => hi
  | .high => upper hi xs

def Live (a : Pass) (r : RegMap) (p endPtr : PAddr) (lo hi : Nat) : Prop :=
  r.get 10 = BitVec.ofNat 64 lo ∧
  match a with
  | .low => r.get 13 = p ∧ r.get 14 = endPtr ∧ r.get 15 = 6 ∧ r.get 16 = 0x4b
  | .high => r.get 11 = p ∧ r.get 12 = endPtr ∧ r.get 13 = 6 ∧ r.get 14 = 0x4b ∧
      r.get 18 = BitVec.ofNat 64 hi

def Saved (r q : RegMap) := ∀ j : BitVec 5, j.toNat < 10 → q.get j = r.get j

structure Loop where
  entry : PAddr
  done : PAddr
  sites : List Site
  visit : Region → List Site

def Loop.trace (c : Loop) (xs : List Region) := xs.flatMap c.visit

def Step (a : Pass) (c : Loop) : Prop :=
  ∀ {bank m p endPtr lo hi x r}, Row bank m p x → lo < hi → hi ≤ x.start.toNat →
    validEntry x → Live a r p endPtr lo hi →
    ∃ q, c.visit x ⊆ c.sites ∧ Saved r q ∧ Live a q (p+24) endPtr lo (a.result hi [x]) ∧
      Early.run c.entry ⟨r,m⟩ (c.visit x) bank =
        some ((if p+24 = endPtr then c.done else c.entry),⟨q,m⟩)

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def contract (cpu : CPU) (a : Pass) (c : Loop) (p : PAddr) (lo hi : Nat)
    (xs : List Region) (r : RegMap) (m : Memory) : Binary.Contract GF where
  entry := c.entry
  exitPC := c.done
  code := Early.code c.sites
  pre := (Early.State.mk r m).own cpu
  post := iprop% ∃ q, ⌜Saved r q ∧ Live a q (limit p xs) (limit p xs) lo (a.result hi xs)⌝ ∗
    (Early.State.mk q m).own cpu

end M0.FrameMeta.Extrema
