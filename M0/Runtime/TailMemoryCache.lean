import M0.Runtime.TailMemoryCacheState

/-! Long runs of ordinary blocks reuse one sparse memory overlay per span.
Special blocks run their original semantics on the exact erased state.
Both the register and memory caches are invisible to the path proof. -/

namespace M0.Runtime.Replay
open MachCSL LeanRV64D Cached

def Piece.cached (p : Piece) (bank : RamBank) (s : State) : Option (PAddr × State) :=
  match p.sites with
  | some xs => block p.pc s xs bank
  | none => (p.run bank s.erase).map fun q => (q.1, State.ofState q.2)

theorem Piece.cached_eq (p : Piece) (bank : RamBank) (s : State) :
    (p.cached bank s).map erase = p.run bank s.erase := by
  have h := p.agrees
  unfold cached
  cases he : p.sites with
  | none =>
    cases p.run bank s.erase <;> simp [erase]
  | some xs =>
    rw [he] at h
    exact (block_eq p.pc s xs bank).trans (h bank s.erase).symm

/-- Branch on the state, not on a function-valued register map. That
keeps materialization outside the closure used for subsequent reads. -/
@[noinline] def Cached.State.refresh (t : State) (n : Nat) : State :=
  if n % 64 = 0 then {t with regs := (freeze t.regs).read} else t

@[simp] theorem Cached.State.refresh_eq (t : State) (n : Nat) : t.refresh n = t := by
  simp [Cached.State.refresh]

namespace Program

def cachedStep (p : Program) (bank : RamBank) (pc : PAddr) (s : State) :=
  (p.lookup pc).bind fun b => b.cached bank s

theorem cachedStep_eq (p : Program) (bank : RamBank) (pc : PAddr) (s : State) :
    (p.cachedStep bank pc s).map erase = p.step bank pc s.erase := by
  unfold cachedStep step
  cases p.lookup pc with
  | none => rfl
  | some b => exact b.cached_eq bank s

def loop (p : Program) (bank : RamBank) (pc : PAddr) (s : State) :
    Nat → Option (PAddr × State)
  | 0 => some (pc, s)
  | n+1 =>
    match p.cachedStep bank pc s with
    | none => none
    | some (dest, t) =>
      p.loop bank dest (t.refresh n) n

theorem loop_eq (p : Program) (bank : RamBank) (pc : PAddr) (s : State) (n : Nat) :
    (p.loop bank pc s n).map erase = p.run bank pc s.erase n := by
  induction n generalizing pc s with
  | zero => rfl
  | succ n ih =>
    rw [loop, run, ← cachedStep_eq]
    cases p.cachedStep bank pc s with
    | none => rfl
    | some q =>
      obtain ⟨dest,t⟩ := q
      simp only [Cached.State.refresh_eq]
      exact ih dest t

def executeCached (p : Program) (bank : RamBank) (pc : PAddr) (s : Early.State) (n : Nat) :=
  (p.loop bank pc (State.ofState s) n).map erase

theorem executeCached_eq (p : Program) (bank : RamBank) (pc : PAddr) (s : Early.State) (n : Nat) :
    p.executeCached bank pc s n = p.run bank pc s n := by
  rw [executeCached, loop_eq, State.erase_ofState]

end Program
end M0.Runtime.Replay
