import M0.Runtime.CoverageBase

/-! Search with a block budget. The caller does not have to predict the
branch trace, the size of the device tree walks or the number of AP copies.
Every successful search yields an exact execution and coverage certificate. -/

namespace M0.Runtime.Coverage
open MachCSL Replay

set_option maxHeartbeats 3000000

structure Hit where
  blocks : Nat
  state : Early.State
  seen : Seen

private def seek (p : Program) (bank : RamBank) (target pc : PAddr) (s : Cached.State)
    (m : Seen) (used : Nat) : Nat → Option Hit
  | 0 => if pc = target then some ⟨used, s.erase, m⟩ else none
  | n+1 =>
    if pc = target then some ⟨used, s.erase, m⟩ else
    match p.cachedStep bank pc s with
    | none => none
    | some (dest, t) =>
      seek p bank target dest (t.refresh used) (m.mark pc) (used+1) n

private theorem seek_sound {p : Program} {bank : RamBank} {target pc : PAddr}
    {s : Cached.State} {m : Seen} {used budget : Nat} {hit : Hit}
    (h : seek p bank target pc s m used budget = some hit) :
    ∃ n ≤ budget, hit.blocks = used + n ∧
      track p bank pc s.erase m n = some ((target, hit.state), hit.seen) := by
  induction budget generalizing pc s m used with
  | zero =>
    rw [seek] at h
    split at h
    · cases h
      exact ⟨0, Nat.le_refl _, rfl, by rw [track, ‹pc = target›]⟩
    contradiction
  | succ n ih =>
    rw [seek] at h
    split at h
    · cases h
      exact ⟨0, Nat.zero_le _, rfl, by rw [track, ‹pc = target›]⟩
    cases step : p.cachedStep bank pc s with
    | none => simp [step] at h
    | some pair =>
      obtain ⟨dest,t⟩ := pair
      simp only [step, Cached.State.refresh_eq] at h
      obtain ⟨k, hk, count, run⟩ := ih h
      refine ⟨k+1, Nat.succ_le_succ hk, by omega, ?_⟩
      rw [track, ← Program.cachedStep_eq, step]
      exact run

def search (p : Program) (bank : RamBank) (pc target : PAddr) (s : Early.State) (budget : Nat) :=
  seek p bank target pc (Cached.State.ofState s) Seen.empty 0 budget

theorem search_sound {p : Program} {bank : RamBank} {pc target : PAddr} {s : Early.State}
    {budget : Nat} {hit : Hit} (h : search p bank pc target s budget = some hit) :
    hit.blocks ≤ budget ∧ run p bank pc s hit.blocks = some ((target, hit.state), hit.seen) := by
  obtain ⟨n, bound, hn, hr⟩ := seek_sound h
  rw [Nat.zero_add] at hn
  rw [run_track, hn]
  rw [Cached.State.erase_ofState] at hr
  exact ⟨bound, hr⟩

/-- If the target has no outgoing block, a successful run to it cannot
have passed it earlier. The search therefore cannot stop too soon. -/
private theorem seek_complete {p : Program} {bank : RamBank} {target pc : PAddr}
    {s : Cached.State} {m last : Seen} {n : Nat} {t : Early.State}
    (terminal : p.lookup target = none)
    (run : track p bank pc s.erase m n = some ((target, t), last))
    (used budget : Nat) (bound : n ≤ budget) :
    seek p bank target pc s m used budget = some ⟨used+n, t, last⟩ := by
  induction n generalizing pc s m used budget with
  | zero =>
    simp only [track, Option.some.injEq, Prod.mk.injEq] at run
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := run
    cases budget <;> simp [seek]
  | succ n ih =>
    cases budget with
    | zero => omega
    | succ budget =>
      have neq : pc ≠ target := by
        rintro rfl
        simp [track, Program.step, terminal] at run
      rw [seek, ite_eq_right neq]
      rw [track, ← Program.cachedStep_eq] at run
      cases step : p.cachedStep bank pc s with
      | none => simp [step] at run
      | some pair =>
        obtain ⟨dest,v⟩ := pair
        simp only [step, Option.map_some, Option.bind_some, Cached.erase] at run
        simp only [Cached.State.refresh_eq]
        rw [show used + (n+1) = used + 1 + n by omega]
        exact ih run _ _ (by omega)

theorem search_complete {p : Program} {bank : RamBank} {target pc : PAddr}
    {s t : Early.State} {last : Seen} {n budget : Nat}
    (terminal : p.lookup target = none)
    (exec : run p bank pc s n = some ((target, t), last))
    (bound : n ≤ budget) :
    search p bank pc target s budget = some ⟨n,t,last⟩ := by
  rw [run_track] at exec
  have h := seek_complete (s := Cached.State.ofState s) terminal
    (by rw [Cached.State.erase_ofState]; exact exec) 0 budget bound (last := last) (t := t)
    (m := Seen.empty) (bank := bank) (pc := pc)
  simpa only [search, Nat.zero_add] using h

/-- Extending the budget of a successful search preserves all results,
including coverage. -/
theorem search_stable {p : Program} {bank : RamBank} {pc target : PAddr} {s : Early.State}
    {budget budget' : Nat} {hit : Hit}
    (terminal : p.lookup target = none)
    (h : search p bank pc target s budget = some hit) (larger : hit.blocks ≤ budget') :
    search p bank pc target s budget' = some hit :=
  search_complete terminal (search_sound h).2 larger

end M0.Runtime.Coverage
