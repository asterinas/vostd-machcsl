import M0.Runtime.TailMemoryCache
import M0.Runtime.Early.EarlyCoverage

/-! Count distinct instruction PCs in the pieces selected by a successful
run. A retrying LR/SC piece contributes its rows once. Ordinary pieces
contribute only after all instructions in the block have run. -/

namespace M0.Runtime.Coverage
open MachCSL M0.Runtime.Replay

set_option maxHeartbeats 4000000
set_option maxRecDepth 65536

/-- One bit per halfword, with the same indexing as the offline proof.
Each lookup reads a single word, independent of the number of visits. -/
structure Seen where
  words : Array Nat
  size : words.size = 2048

namespace Seen

def empty : Seen := ⟨Array.replicate 2048 0, by simp⟩

private theorem bound (m : Seen) (pc : PAddr) : Early.pcIndex pc / 64 < m.words.size := by
  rw [m.size]
  unfold Early.pcIndex
  omega

def has (m : Seen) (pc : PAddr) : Bool :=
  (m.words[Early.pcIndex pc / 64]'(m.bound pc)).testBit (Early.pcIndex pc % 64)

def mark (m : Seen) (pc : PAddr) : Seen :=
  if m.has pc then m else
    let i := Early.pcIndex pc / 64
    let bits := m.words[i]'(m.bound pc) ||| (1 <<< (Early.pcIndex pc % 64))
    ⟨m.words.set i bits (m.bound pc), by simp [m.size]⟩

@[simp] theorem has_empty (pc : PAddr) : empty.has pc = false := by simp [empty, has]

@[simp] theorem has_mark (m : Seen) (pc q : PAddr) :
    (m.mark pc).has q = true ↔ m.has q = true ∨ Early.pcIndex pc = Early.pcIndex q := by
  unfold mark
  split
  · rename_i h
    constructor
    · exact Or.inl
    rintro (hx | hx)
    · exact hx
    unfold has at *
    simpa only [hx] using h
  · simp only [has, Array.getElem_set]
    split
    · rename_i h
      rw [Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow,
        Bool.or_eq_true, decide_eq_true_eq]
      have he : Early.pcIndex pc % 64 = Early.pcIndex q % 64 ↔
          Early.pcIndex pc = Early.pcIndex q := by omega
      rw [he]
      simp only [h]
    · rw [or_iff_left (by omega)]

end Seen

/-- Carry a bitmap alongside exactly the same transitions as Program.run. -/
def track (p : Program) (bank : RamBank) (pc : PAddr) (s : Early.State) (m : Seen) :
    Nat → Option ((PAddr × Early.State) × Seen)
  | 0 => some ((pc, s), m)
  | n+1 => (p.step bank pc s).bind fun q => track p bank q.1 q.2 (m.mark pc) n

/-- Compose adjacent checks without losing previously visited PCs. -/
theorem track_add (p : Program) (bank : RamBank) (pc : PAddr) (s : Early.State)
    (m : Seen) (i j : Nat) :
    track p bank pc s m (i + j) = (track p bank pc s m i).bind fun q =>
      track p bank q.1.1 q.1.2 q.2 j := by
  induction i generalizing pc s m with
  | zero => rw [Nat.zero_add, track, Option.bind_some]
  | succ i ih =>
    rw [Nat.succ_add, track, track, Option.bind_assoc]
    exact congrArg (Option.bind _) (funext fun q => ih q.1 q.2 (m.mark pc))

private def cached (p : Program) (bank : RamBank) (pc : PAddr) (s : Cached.State) (m : Seen) :
    Nat → Option ((PAddr × Cached.State) × Seen)
  | 0 => some ((pc, s), m)
  | n+1 =>
    match p.cachedStep bank pc s with
    | none => none
    | some (dest, t) =>
      cached p bank dest (t.refresh n) (m.mark pc) n

private def eraseState (out : (PAddr × Cached.State) × Seen) :=
  (Cached.erase out.1, out.2)

private theorem cached_eq (p : Program) (bank : RamBank) (pc : PAddr) (s : Cached.State)
    (m : Seen) (n : Nat) :
    (cached p bank pc s m n).map eraseState = track p bank pc s.erase m n := by
  induction n generalizing pc s m with
  | zero => rfl
  | succ n ih =>
    rw [cached, track, ← Program.cachedStep_eq]
    cases p.cachedStep bank pc s with
    | none => rfl
    | some q =>
      obtain ⟨dest, t⟩ := q
      simp only [Cached.State.refresh_eq]
      exact ih dest t (m.mark pc)

def run (p : Program) (bank : RamBank) (pc : PAddr) (s : Early.State) (n : Nat) :=
  (cached p bank pc (Cached.State.ofState s) Seen.empty n).map eraseState

theorem run_track (p : Program) (bank : RamBank) (pc : PAddr) (s : Early.State) (n : Nat) :
    run p bank pc s n = track p bank pc s Seen.empty n := by
  rw [run, cached_eq, Cached.State.erase_ofState]

theorem erase (p : Program) (bank : RamBank) (pc : PAddr) (s : Early.State) (m : Seen) (n : Nat) :
    (track p bank pc s m n).map Prod.fst = p.run bank pc s n := by
  induction n generalizing pc s m with
  | zero => rfl
  | succ n ih =>
    rw [track, Program.run]
    cases p.step bank pc s with
    | none => rfl
    | some q => exact ih q.1 q.2 (m.mark pc)

theorem run_eq (p : Program) (bank : RamBank) (pc : PAddr) (s : Early.State) (n : Nat) :
    (run p bank pc s n).map Prod.fst = p.run bank pc s n :=
  by rw [run_track, erase]

def entries : Program → List Piece
  | .leaf b => [b]
  | .fork _ l r => entries l ++ entries r

/-- The allocator's short return path enters the epilogue of its
successful return block. Such a pair occupies adjacent sibling leaves.
Suppress the shorter list only if both blocks were selected and their
actual PC lists certify the suffix relation. -/
private def shared (live : PAddr → Bool) : Program → Program → Bool
  | .leaf a, .leaf b => live a.pc && live b.pc &&
      (b.rows.map Prod.fst).isSuffixOf (a.rows.map Prod.fst)
  | _, _ => false

private theorem shared_spec {live : PAddr → Bool} {l r : Program}
    (h : shared live l r = true) :
    ∃ a b, l = .leaf a ∧ r = .leaf b ∧ live a.pc = true ∧ live b.pc = true ∧
      (b.rows.map Prod.fst).isSuffixOf (a.rows.map Prod.fst) = true := by
  cases l <;> cases r <;> simp only [shared, Bool.and_eq_true] at h
  · exact ⟨_,_,rfl,rfl,h.1.1,h.1.2,h.2⟩
  all_goals contradiction

private def selectRows (live : PAddr → Bool) : Program → List PAddr
  | .leaf b => if live b.pc then b.rows.map Prod.fst else []
  | .fork _ l r =>
    if shared live l r then selectRows live l else selectRows live l ++ selectRows live r

def pcs (p : Program) (m : Seen) : List PAddr := selectRows m.has p
def allPCs (p : Program) : List PAddr := selectRows (fun _ => true) p

def count (p : Program) (m : Seen) : Nat := (pcs p m).length

private theorem mem_selectRows (live : PAddr → Bool) (p : Program) (q : PAddr) :
    q ∈ selectRows live p ↔
      q ∈ (((entries p).filter fun b => live b.pc).flatMap fun b => b.rows.map Prod.fst) := by
  induction p with
  | leaf b =>
    cases h : live b.pc <;> simp [selectRows,entries,h]
  | fork pivot l r ihl ihr =>
    rw [selectRows,entries,List.filter_append,List.flatMap_append,List.mem_append,← ihl,← ihr]
    split
    · rename_i h
      obtain ⟨a,b,rfl,rfl,ha,hb,sub⟩ := shared_spec h
      simp only [selectRows,ite_eq_left ha,ite_eq_left hb]
      exact ⟨Or.inl, fun h => h.elim id (fun hq =>
        (List.isSuffixOf_iff_suffix.mp sub).sublist.subset hq)⟩
    exact List.mem_append

/-- The selected PC list remains a subsequence of the static list even
when only the shorter of two overlapping blocks ran. -/
theorem subset_all (p : Program) (m : Seen) : (pcs p m).Sublist (allPCs p) := by
  unfold pcs allPCs
  induction p with
  | leaf b =>
    cases h : m.has b.pc <;> simp [selectRows,h]
  | fork pivot l r ihl ihr =>
    rw [selectRows,selectRows]
    split
    · rename_i h
      obtain ⟨a,b,rfl,rfl,_,_,sub⟩ := shared_spec h
      simp [shared,sub,ihl]
    rename_i absent
    split
    · rename_i h
      obtain ⟨a,b,rfl,rfl,_,_,sub⟩ := shared_spec h
      cases ha : m.has a.pc <;> cases hb : m.has b.pc <;>
        simp [selectRows,ha,hb,shared,sub] at absent ⊢
      exact (List.isSuffixOf_iff_suffix.mp sub).sublist
    exact ihl.append ihr

theorem subset (p : Program) (m : Seen) :
    (pcs p m).Sublist (p.rows.map Prod.fst) := by
  unfold pcs
  induction p with
  | leaf b =>
    cases h : m.has b.pc <;> simp [selectRows,Program.rows,h]
  | fork pivot l r ihl ihr =>
    rw [selectRows,Program.rows,List.map_append]
    split
    · exact ihl.trans (List.sublist_append_left _ _)
    exact ihl.append ihr

theorem entry {p : Program} {a : PAddr} {b : Piece} (h : p.lookup a = some b) :
    b ∈ entries p := by
  induction p with
  | leaf t =>
    rw [Program.lookup] at h
    split at h
    · cases Option.some.inj h
      exact .head _
    contradiction
  | fork pivot l r ihl ihr =>
    rw [Program.lookup] at h
    split at h
    · exact List.mem_append_left _ (ihl h)
    exact List.mem_append_right _ (ihr h)

variable {p : Program} {bank : RamBank} {pc : PAddr} {s : Early.State}
  {n : Nat} {out : PAddr × Early.State} {m last : Seen}

private theorem marked (h : track p bank pc s m n = some (out, last)) (q : PAddr) :
    last.has q = true ↔ m.has q = true ∨
      ∃ k < n, ∃ a t, p.run bank pc s k = some (a, t) ∧ Early.pcIndex a = Early.pcIndex q := by
  induction n generalizing pc s m with
  | zero =>
    cases h
    simp
  | succ n ih =>
    rw [track] at h
    obtain ⟨⟨a, t⟩, he, h⟩ := Option.bind_eq_some_iff.mp h
    rw [ih h, Seen.has_mark]
    constructor
    · rintro ((hx | hx) | ⟨k, hk, b, u, hr, hx⟩)
      · exact .inl hx
      · exact .inr ⟨0, Nat.zero_lt_succ _, pc, s, rfl, hx⟩
      exact .inr ⟨k+1, Nat.succ_lt_succ hk, b, u, by rw [Program.run, he]; exact hr, hx⟩
    · rintro (hx | ⟨k, hk, b, u, hr, hx⟩)
      · exact .inl (.inl hx)
      cases k with
      | zero =>
        cases hr
        exact .inl (.inr hx)
      | succ k =>
        rw [Program.run, he, Option.bind_some] at hr
        exact .inr ⟨k, Nat.lt_of_succ_lt_succ hk, b, u, hr, hx⟩

private theorem findPiece (h : p.run bank pc s n = some out) {k : Nat} (hk : k < n)
    {a : PAddr} {t : Early.State} (hr : p.run bank pc s k = some (a, t)) :
    ∃ b, p.lookup a = some b := by
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt hk
  rw [hj, Nat.add_assoc, Program.run_add, hr, Option.bind_some, Program.run] at h
  obtain ⟨_, hs, _⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨b, hb, _⟩ := Option.bind_eq_some_iff.mp hs
  exact ⟨b, hb⟩

/-- Only the observed block entry matters. The final PC is not counted
until the next transition actually selects its piece. -/
def Visited (p : Program) (bank : RamBank) (pc : PAddr) (s : Early.State) (n : Nat) (q : PAddr) : Prop :=
  ∃ k < n, ∃ a t b, p.run bank pc s k = some (a, t) ∧ p.lookup a = some b ∧
    q ∈ b.rows.map Prod.fst

def Keys (p : Program) := (entries p).map (fun b => Early.pcIndex b.pc)

private theorem unique (ok : (Keys p).Nodup)
    {b c : Piece} (hb : b ∈ entries p) (hc : c ∈ entries p)
    (he : Early.pcIndex b.pc = Early.pcIndex c.pc) : b = c := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
  have h : i = j := by
    apply (ok.getElem_inj (hi := by simpa [Keys] using hi) (hj := by simpa [Keys] using hj)).mp
    simpa [Keys] using he
  subst j
  rfl

theorem exact_pcs (ok : (Keys p).Nodup) (h : run p bank pc s n = some (out, last)) (q : PAddr) :
    q ∈ pcs p last ↔ Visited p bank pc s n q := by
  have hr : p.run bank pc s n = some out := by rw [← run_eq, h]; rfl
  rw [run_track] at h
  rw [pcs, mem_selectRows]
  simp only [List.mem_flatMap, List.mem_filter]
  constructor
  · rintro ⟨b, ⟨hb, hv⟩, hq⟩
    obtain hx | ⟨k, hk, a, t, hp, hslot⟩ := (marked h b.pc).mp hv
    · simp at hx
    obtain ⟨c, hc⟩ := findPiece hr hk hp
    have ep := (Program.selected hc).1
    rw [ep] at hslot
    have eb := unique ok (entry hc) hb hslot
    subst c
    exact ⟨k, hk, a, t, b, hp, hc, hq⟩
  · rintro ⟨k, hk, a, t, b, hp, hc, hq⟩
    refine ⟨b, ⟨entry hc, (marked h b.pc).mpr (.inr ⟨k, hk, a, t, hp, ?_⟩)⟩, hq⟩
    rw [(Program.selected hc).1]

theorem distinctKeys (seen : Nat) (xs : List Piece)
    (h : Early.fresh seen (xs.map Piece.pc) = true) :
    (xs.map (fun b => Early.pcIndex b.pc)).Nodup := by
  induction xs generalizing seen with
  | nil => simp
  | cons b xs ih =>
    rw [List.map_cons, Early.fresh, Bool.and_eq_true] at h
    refine List.nodup_cons.mpr ⟨?_, ih _ h.2⟩
    intro bad
    obtain ⟨c, hc, he⟩ := List.mem_map.mp bad
    have hx := (Early.fresh_sound _ _ h.2).2 c.pc (List.mem_map.mpr ⟨c, hc, rfl⟩)
    simp only [he, Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_self,
      Bool.or_true, Bool.true_eq_false] at hx

end M0.Runtime.Coverage
