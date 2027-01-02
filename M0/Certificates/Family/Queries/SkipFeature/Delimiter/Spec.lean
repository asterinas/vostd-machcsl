import M0.Certificates.Family.Queries.ByteScan.Link

/-! The init section has a second copy of SplitInternal::next. Its
scalar delimiter scan has the same cursor and result as the library
copy in the parser, but its branches target different linked PCs. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipFeature.Delimiter
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped ByteScan Property

set_option maxRecDepth 65536
set_option maxHeartbeats 4400000

variable [w : Stack.Window] {h : Mask} {d : Data}
  {s : Model} {j used total left : Nat} {key : PAddr}

def start := rv_pc% KA.isaNext [40]
def nextPC := rv_pc% KA.isaNext [42]
def hitPC := rv_pc% KA.isaNext [52]
def missPC := rv_pc% KA.isaNext [45]
/-- A semantic witness that the split stops at the first delimiter.
A failed search exposes the final byte kept in a3. -/
inductive First (key : PAddr) (data : Bytes) : Nat → Nat → ByteScan.Result → Prop where
  | found {j n : Nat} (hit : (Loop.split key).test (data j) = true) :
      First key data j (n+1) (.hit 0 (data j))
  | last {j : Nat} (miss : (Loop.split key).test (data j) = false) :
      First key data j 1 (.miss (data j))
  | skip {j n : Nat} {q : ByteScan.Result} (miss : (Loop.split key).test (data j) = false)
      (tail : First key data (j+1) n q) : First key data j (n+1) q.bump

variable {q : ByteScan.Result} {data : Bytes}

omit w in
theorem First.seen (key : PAddr) (data : Bytes) (j : Nat) (positive : 0 < left) :
    First key data j left (search data (Loop.split key).test j left) := by
  induction left generalizing j with
  | zero => omega
  | succ n ih =>
    rw [search]
    dsimp only
    split
    · exact .found ‹_›
    rename_i no
    have miss := Bool.eq_false_iff.mpr no
    split
    · subst n
      exact .last miss
    exact .skip miss (ih _ (by omega))

omit w in
theorem First.nonempty (first : First key data j left q) : 0 < left := by
  cases first <;> omega

def exitPC : ByteScan.Result → PAddr
  | .hit .. => hitPC
  | .miss .. => missPC

/-- Reuse the library scanner's result and register image. Only the
branch addresses change for the copy of the loop linked into init. -/
def finish (key : PAddr) (src : Storage) (s : Model) (j used total left : Nat)
    (ans : ByteScan.Result) : PAddr × Model :=
  (exitPC ans,((Loop.split key).finish src s j used total left ans).2)

end M0.Runtime.Reloc.Family.Queries.SkipFeature.Delimiter
