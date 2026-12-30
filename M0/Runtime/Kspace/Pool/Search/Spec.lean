import M0.Runtime.Metadata.Scan.Route
import M0.Runtime.PadIntegral.Spec

/-! Search the count words of a BuddySet with `limit` buckets. The
exclusive bound doubles as the result for an exhausted search. `First`
specifies the uninspected suffix independently of the memory layout. -/
namespace M0.Runtime.Kspace.Pool.Search
open MachCSL M0.Early Metadata Iris

def first (counts : Nat → PAddr) (start limit : Nat) : Nat :=
  if start < limit then
    if counts start = 0 then first counts (start+1) limit else start
  else limit
termination_by limit - start

structure First (counts : Nat → PAddr) (start limit k : Nat) : Prop where
  lower : start ≤ k
  upper : k ≤ limit
  skipped : ∀ i, start ≤ i → i < k → counts i = 0
  nonzero : k < limit → counts k ≠ 0

theorem first_spec {counts : Nat → PAddr} {start limit : Nat} (bound : start ≤ limit) :
    First counts start limit (first counts start limit) := by
  rw [first]
  split
  · rename_i lt
    split
    · rename_i empty
      have rest := first_spec (counts := counts) (start := start+1) lt
      refine ⟨Nat.le_trans (Nat.le_succ _) rest.lower,rest.upper,?_,rest.nonzero⟩
      intro i lo hi
      by_cases eq : i = start
      · exact eq ▸ empty
      exact rest.skipped i (by omega) hi
    · exact ⟨Nat.le_refl _,bound,by intros; omega,fun _ => by assumption⟩
  · exact ⟨bound,Nat.le_refl _,by intros; omega,by intros; omega⟩
termination_by limit - start

def offset (i : Nat) := BitVec.ofNat 64 i <<< 5
def countVA (base : PAddr) (i : Nat) := base + offset i + 16

structure Ready (bank : RamBank) (base : PAddr) (counts : Nat → PAddr)
    (req limit : Nat) (s : State) : Prop where
  small : req < limit
  order : s.regs.get 9 = BitVec.ofNat 64 req
  pool : s.regs.get 10 = base
  read : ∀ i, req ≤ i → i < limit → PadIntegral.Read bank s.mem (countVA base i) 8 (counts i)

structure Preserved (s t : State) : Prop where
  mem : t.mem = s.mem
  keeps : ∀ k : BitVec 5, k ∉ [11,12,13,14,18] → t.regs.get k = s.regs.get k

structure Post (limit k : Nat) (s t : State) : Prop extends Preserved s t where
  found : k < limit → t.regs.get 18 = BitVec.ofNat 64 k

/-- Positions within a single instance of `BuddySet::alloc_chunk`.
A later match uses a separate three-instruction bounds check. -/
def entry (p : PAddr) := p + 0x188
def foundPC (p : PAddr) := p + 0x2e
def emptyPC (p : PAddr) := p + 0x1c0
def exitPC (p : PAddr) (limit k : Nat) := if k < limit then foundPC p else emptyPC p

structure Code where
  first : List Site
  check : List Site
  setup : List Site
  probe : List Site
  advance : List Site
  accept : List Site

def Code.sites (c : Code) :=
  (c.first ++ c.check ++ c.setup) ++ (c.probe ++ c.advance) ++ c.accept

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (p : PAddr) (c : Code) (limit k : Nat) (s : State) : Binary.Contract GF :=
  Borrow.Segment.contract cpu (entry p) (exitPC p limit k) c.sites s (Post limit k s)

end M0.Runtime.Kspace.Pool.Search
