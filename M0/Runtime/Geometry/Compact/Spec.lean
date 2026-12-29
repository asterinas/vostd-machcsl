import M0.Code.Advance
import M0.Runtime.Geometry.Emit.Move
import M0.Runtime.Geometry.Search.Access

/-! The final scan of the normalizer. Consecutive tags determine both the
trace and the output. The code adds RV64 lengths even if its input is not
a partition, so the geometric interpretation is proved separately. -/
namespace M0.Runtime.Geometry.Normalize.Compact
open MachCSL LeanRV64D M0.Bare M0.Mapped M0.Early M0.Regions
open M0.Regions.Normalize M0.Regions.Normalize.Merge M0.Runtime.Geometry.Conditions

set_option maxHeartbeats 4000000
set_option maxRecDepth 65536

def squash (x : Region) : List Region → List Region
  | [] => [x]
  | y :: ys => if y.tag = x.tag then squash (unionRow x y) ys else x :: squash y ys

def compact : List Region → List Region
  | [] => []
  | x :: xs => squash x xs

def enter := normalizeRegions_at260 ++ normalizeRegions_at262 ++ normalizeRegions_at263 ++ normalizeRegions_at267
def loopPC := rv_next% base [282]
def advancePC := rv_next% base [278]
def donePC := rv_next% base [299]
def header := normalizeRegions_at282 ++ normalizeRegions_at283.take 4

def visit (a b : BitVec 8) :=
  header ++ (compareSites ++ if b = a then equalSites else moveSites)

def tailSites (a : BitVec 8) : List Region → List Site
  | [] => normalizeRegions_at299
  | y :: ys => normalizeRegions_at278 ++ (visit a y.tag ++ tailSites y.tag ys)

def sites : List Region → List Site
  | [] => short false
  | [_] => short true
  | x :: y :: ys => enter ++ (visit x.tag y.tag ++ tailSites y.tag ys)

theorem rowsAt_iff {xs : Bytes} {rs : List Region} {k : Nat} :
    Search.Rows xs k rs ↔ ∀ i (hi : i < rs.length), rs[i].atOffset xs ((k + i) * 24) := by
  induction rs generalizing k with
  | nil => simp [Search.Rows]
  | cons x rs ih =>
    rw [Search.Rows,ih]
    constructor
    · rintro ⟨h,t⟩ (_|i) hi
      · exact h
      simpa only [List.getElem_cons_succ,show k + i.succ = k+1 + i by omega] using
        t i (Nat.lt_of_succ_lt_succ hi)
    · intro h
      refine ⟨h 0 (by simp),fun i hi => ?_⟩
      simpa only [List.getElem_cons_succ,show k + i.succ = k+1 + i by omega] using
        h i.succ (Nat.succ_lt_succ hi)

theorem encoded_iff {xs : Bytes} {rs : List Region} :
    encodes xs rs ↔ read xs 0x3000 8 = word rs.length ∧ Search.Rows xs 0 rs := by
  simp only [encodes,word,rowsAt_iff,Nat.zero_add]

/-- The uncommitted output row is at k. Row j is the next unread input.
The length in memory stays n until the final store. -/
structure Scan (r : RegMap) (n j k : Nat) : Prop where
  stack : r.get 2 = sp
  output : r.get 8 = Collect.output
  index : r.get 10 = word j
  addr : r.get 12 = tmp + 0x3000
  used : r.get 13 = word (k+1)
  src : r.get 14 = tmp + word (j*24+16)
  buffer : r.get 15 = tmp
  bound : r.get 16 = 513
  limit : r.get 17 = 511
  capacity : r.get 19 = 0x3000
  last : r.get 28 = word (n-1)

def Result (xs dst : Bytes) (k : Nat) (rs : List Region) (s : Early.State) : Prop :=
  Merge.check s.regs = true ∧ ∃ out, s.mem = work out dst ∧
    read out 0x3000 8 = word (k + rs.length) ∧ Search.Rows out k rs ∧
    ∀ a, a < k*24 → out a = xs a

end M0.Runtime.Geometry.Normalize.Compact
