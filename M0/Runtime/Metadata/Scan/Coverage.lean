import M0.Runtime.Metadata.Scan.Geometry
import M0.Runtime.Metadata.Scan.Enumeration

/-! A scan visits the page-rounded allocator prefix except for the
descriptor pages themselves. The pieces are ordered by physical
address, so later iterations cannot revisit a claimed descriptor. -/
namespace M0.Runtime.Metadata.Scan
open MachCSL Pools FrameMeta Allocation Borrow

variable {b : BootConfig} {c : Cursors} {r : FreeRAM} {i j : Item} {xs : List Item}
    {x : Interval} {a : PAddr}

theorem Interval.nonempty_of_contains (hit : x.contains a) : x.nonempty = true := by
  rw [nonempty,BitVec.ult_eq_decide,decide_eq_true_eq]
  exact Nat.lt_of_le_of_lt hit.1 hit.2

theorem Model.member (m : Model) (hit : (m.piece i).contains a) : i ∈ m.pieces :=
  m.mem_pieces.mpr (Interval.nonempty_of_contains hit)

theorem Model.coverage (m : Model) (a : PAddr) :
    (∃ i ∈ m.pieces, (m.piece i).contains a) ↔
      ((m.used .low).contains a ∨ (m.used .high).contains a) ∧
        ¬(m.d.base ≤ a ∧ a < m.d.stop) := by
  constructor
  · rintro ⟨⟨pool,side⟩,_,hit⟩
    have h := (m.difference pool a).mp (by cases side; exact .inl hit; exact .inr hit)
    exact ⟨by cases pool; exact .inl h.1; exact .inr h.1,h.2⟩
  rintro ⟨used,other⟩
  have pick (k : Pool) (inPool : (m.used k).contains a) :
      ∃ i ∈ m.pieces, (m.piece i).contains a := by
    rcases (m.difference k a).mpr ⟨inPool,other⟩ with left | right
    · exact ⟨⟨k,.left⟩,m.member left,left⟩
    exact ⟨⟨k,.right⟩,m.member right,right⟩
  exact used.elim (pick .low) (pick .high)

def Model.before (m : Model) (i j : Item) := (m.piece i).hi ≤ (m.piece j).lo

private theorem Model.orderPool (m : Model) (k : Pool) (h : m.d.base ≤ m.d.stop) :
    (m.byPool k).Pairwise m.before := by
  unfold byPool
  apply List.Pairwise.filter
  rw [List.pairwise_cons]
  refine ⟨?_,by simp⟩
  intro j member
  obtain rfl := List.mem_singleton.mp member
  simp only [before,piece,left,right,BitVec.ult_eq_decide,decide_eq_true_eq,BitVec.le_def]
  rw [BitVec.le_def] at h
  split <;> split <;> omega

theorem sorted (p : Plan b) (supply : Captured.Supply b c r) :
    (model b c).pieces.Pairwise (model b c).before := by
  let m := model b c
  have ok : m.d.base ≤ m.d.stop := Nat.le_of_lt (ordered p)
  apply List.pairwise_append.mpr
  refine ⟨m.orderPool .low ok,m.orderPool .high ok,?_⟩
  intro i left j right
  obtain ⟨low,_⟩ := (m.mem_byPool .low).mp left
  obtain ⟨high,visible⟩ := (m.mem_byPool .high).mp right
  have used := m.usedPositive j visible
  have lo := (m.within i).2
  have hi := (m.within j).1
  rw [low] at lo
  rw [high] at used hi
  have upper := Nat.le_trans supply.valid.low.ordered
    (Nat.le_trans (Nat.le_of_eq (congrArg BitVec.toNat supply.low)) (Arena.ofBoot b).below)
  exact Nat.le_trans lo (Nat.le_trans upper (Nat.le_trans (highActive p supply used).1 hi))

theorem separated (p : Plan b) (supply : Captured.Supply b c r)
    (suf : (i :: xs) <:+ (model b c).pieces) (mem : j ∈ xs) :
    ((model b c).piece i).hi ≤ ((model b c).piece j).lo :=
  (List.pairwise_cons.mp ((sorted p supply).sublist suf.sublist)).1 j mem

theorem distinct (p : Plan b) (supply : Captured.Supply b c r)
    (suf : (i :: xs) <:+ (model b c).pieces) (mem : j ∈ xs)
    {v w : PAddr} (first : ((model b c).piece i).contains v)
    (later : ((model b c).piece j).contains w) : v < w :=
  Nat.lt_of_lt_of_le first.2 (Nat.le_trans (separated p supply suf mem) later.1)

end M0.Runtime.Metadata.Scan
