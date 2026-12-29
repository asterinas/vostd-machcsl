import M0.Runtime.Reloc.Action

/-! Lift successful symbolic interpretation through the actual PC dispatcher.
The code rows and control-flow checks all come from Replay.Program. -/

namespace M0.Runtime.Reloc
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

variable [w : Stack.Window]

def sites (d : Data) (pc : PAddr) (s : Model) : List Site → Option (PAddr × Model)
  | [] => some (pc,s)
  | i :: xs =>
    if pc = i.pc then
      (act d i.pc (i.row.npc i.pc) s i.act).bind fun q => sites d q.1 q.2 xs
    else none

def step (p : Replay.Program) (d : Data) (pc : PAddr) (s : Model) := do
  let b ← p.lookup pc
  let xs ← b.sites
  sites d pc s xs

def run (p : Replay.Program) (d : Data) (pc : PAddr) (s : Model) :
    Nat → Option (PAddr × Model)
  | 0 => some (pc,s)
  | n+1 => (step p d pc s).bind fun q => run p d q.1 q.2 n

variable {p : Replay.Program} {d : Data} {e : Env} {st : Bytes} {frame : Bytes → Memory}
  {bank : RamBank} {pc pf : PAddr} {s t : Model}

theorem sites_eq (acc : Backing e d bank frame) (mem : Match e st s.cells)
    {xs : List Site} (h : sites d pc s xs = some (pf,t)) :
    ∃ u, Early.run pc (s.atFrame e st frame) xs bank = some (pf,t.atFrame e u frame) ∧
      Match e u t.cells ∧ Allows d st u := by
  induction xs generalizing pc s st with
  | nil =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨st,rfl,mem,.refl _ _⟩
  | cons i xs ih =>
    rw [sites] at h
    split at h
    case isFalse => cases h
    rename_i ok
    obtain ⟨⟨q,v⟩,act,tail⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨u,hx,mu,au⟩ := act_eq acc mem act
    obtain ⟨z,hz,mz,az⟩ := ih mu tail
    refine ⟨z,?_,mz,au.trans az⟩
    rw [Early.run,ite_eq_left ok,hx,Option.bind_some]
    exact hz

theorem step_eq (acc : Backing e d bank frame) (mem : Match e st s.cells)
    (h : step p d pc s = some (pf,t)) :
    ∃ u, p.step bank pc (s.atFrame e st frame) = some (pf,t.atFrame e u frame) ∧
      Match e u t.cells ∧ Allows d st u := by
  obtain ⟨b,look,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨xs,hx,run⟩ := Option.bind_eq_some_iff.mp h
  have eq := b.agrees
  rw [hx] at eq
  have se : b.run bank (s.atFrame e st frame) = Early.run b.pc (s.atFrame e st frame) xs bank := eq _ _
  rw [Replay.Program.step,look,Option.bind_some,se,← (Replay.Program.selected look).1]
  exact sites_eq acc mem run

theorem Backing.run_eq (acc : Backing e d bank frame) (mem : Match e st s.cells)
    {n : Nat} (h : run p d pc s n = some (pf,t)) :
    ∃ u, p.run bank pc (s.atFrame e st frame) n = some (pf,t.atFrame e u frame) ∧
      Match e u t.cells ∧ Allows d st u := by
  induction n generalizing pc s st with
  | zero =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨st,rfl,mem,.refl _ _⟩
  | succ n ih =>
    rw [run] at h
    obtain ⟨⟨q,v⟩,head,tail⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨u,hx,mu,au⟩ := step_eq acc mem head
    obtain ⟨z,hz,mz,az⟩ := ih mu tail
    refine ⟨z,?_,mz,au.trans az⟩
    rw [Replay.Program.run,hx,Option.bind_some]
    exact hz

theorem run_eq {m : Memory} (acc : Access e d bank m) (mem : Match e st s.cells)
    {n : Nat} (h : run p d pc s n = some (pf,t)) :
    ∃ u, p.run bank pc (s.state e st m) n = some (pf,t.state e u m) ∧
      Match e u t.cells ∧ Allows d st u :=
  (Access.backing acc).run_eq mem h

end M0.Runtime.Reloc
