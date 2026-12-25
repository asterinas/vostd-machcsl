import M0.Runtime.Program

/-! Periodically materialize all 32 registers. The function representation
of a register file otherwise retains every old write, including all earlier
stack versions held by loads. Materialization is extensionally the identity. -/

namespace M0.Runtime.Replay
open MachCSL LeanRV64D

/-- A wrapper ensures that the compiler materializes the array before
returning a function, instead of recomputing it on every lookup. -/
structure Frozen where
  read : RegMap

@[noinline] def freeze (r : RegMap) : Frozen :=
  let a := Vector.ofFn fun j : Fin 32 => r (BitVec.ofNat 5 j.val)
  ⟨fun i => a[i.toNat]'(i.isLt)⟩

@[simp] theorem freeze_eq (r : RegMap) : (freeze r).read = r := by
  funext i
  simp [freeze]

def cache (s : Early.State) (n : Nat) : Early.State :=
  if n % 64 = 0 then {s with regs := (freeze s.regs).read} else s

theorem cache_eq (s : Early.State) (n : Nat) : cache s n = s := by
  simp [cache, freeze_eq]

namespace Program
def execute (p : Program) (bank : RamBank) (pc : PAddr) (s : Early.State) :
    Nat → Option (PAddr × Early.State)
  | 0 => some (pc, s)
  | n+1 =>
    match p.step bank pc s with
    | none => none
    | some (dest, t) => p.execute bank dest (cache t n) n

theorem execute_eq (p : Program) (bank : RamBank) (pc : PAddr) (s : Early.State) (n : Nat) :
    p.execute bank pc s n = p.run bank pc s n := by
  induction n generalizing pc s with
  | zero => rfl
  | succ n ih =>
    rw [execute, run]
    cases h : p.step bank pc s with
    | none => rfl
    | some q =>
      obtain ⟨dest,t⟩ := q
      simp only [cache_eq, Option.bind_some, ih]

end Program
end M0.Runtime.Replay
