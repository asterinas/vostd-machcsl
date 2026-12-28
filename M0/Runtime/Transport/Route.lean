import M0.Runtime.Transport.Bank

/-! Bridge the two executable representations of straight-line traces.
A flattened site proof checks the PC at every instruction. Reusing it
in the dispatcher requires that the exact same sites, grouped at the
dispatcher entry points, occur in the same order. -/
namespace M0.Runtime.Replay.Program
open MachCSL LeanRV64D M0.Early

set_option maxHeartbeats 1000000

def instructions (p : Program) (pc : PAddr) : Option (List Site) := do
  let b ← p.lookup pc
  let i :: xs ← b.sites | none
  if pc = i.pc then some (i::xs) else none

def flatten (p : Program) : List PAddr → Option (List Site)
  | [] => some []
  | pc :: ps => do
    let xs ← p.instructions pc
    let ys ← p.flatten ps
    return xs ++ ys

variable {p : Program} {bank : RamBank} {entry pc pf : PAddr} {s t : State} {xs : List Site}

private theorem step_of_sites (h : p.instructions entry = some xs)
    (exec : Early.run pc s xs bank = some (pf,t)) : p.step bank pc s = some (pf,t) := by
  unfold instructions at h
  obtain ⟨b,hb,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_ | ⟨i,tail⟩,hi,h⟩ := Option.bind_eq_some_iff.mp h
  · contradiction
  change (if entry = i.pc then some (i::tail) else none) = some xs at h
  split at h
  case isFalse => contradiction
  rename_i he
  obtain rfl := Option.some.inj h
  have hp : pc = i.pc := by
    rw [Early.run] at exec
    split at exec
    · assumption
    contradiction
  have eq := b.agrees
  rw [hi] at eq
  have se : b.run bank s = Early.run b.pc s (i::tail) bank := eq bank s
  rw [← he] at hp
  subst pc
  rw [step,hb,Option.bind_some,se,← (selected hb).1]
  exact exec

private theorem append_sites (pc : PAddr) (s : State) (xs ys : List Site) (bank : RamBank) :
    Early.run pc s (xs ++ ys) bank =
      (Early.run pc s xs bank).bind (fun q => Early.run q.1 q.2 ys bank) := by
  induction xs generalizing pc s with
  | nil => rfl
  | cons i xs ih =>
    rw [List.cons_append, Early.run, Early.run]
    split
    · rw [Option.bind_assoc]
      exact congrArg (Option.bind _) (funext fun q => ih q.1 q.2)
    rfl

theorem of_sites {pcs : List PAddr} (flat : p.flatten pcs = some xs)
    (exec : Early.run pc s xs bank = some (pf,t)) :
    p.run bank pc s pcs.length = some (pf,t) := by
  induction pcs generalizing xs pc s with
  | nil =>
    obtain rfl := Option.some.inj flat
    exact exec
  | cons a ps ih =>
    rw [flatten] at flat
    obtain ⟨ys,hy,flat⟩ := Option.bind_eq_some_iff.mp flat
    obtain ⟨zs,hz,eq⟩ := Option.bind_eq_some_iff.mp flat
    obtain rfl := Option.some.inj eq
    rw [append_sites] at exec
    obtain ⟨⟨q,u⟩,step,tail⟩ := Option.bind_eq_some_iff.mp exec
    rw [List.length_cons,run,step_of_sites hy step,Option.bind_some]
    exact ih hz tail

end M0.Runtime.Replay.Program
