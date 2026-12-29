import M0.Runtime.Transport.Memory
import M0.Runtime.Coverage

/-! Lift successful executions through a memory simulation, preserving
the selected blocks and the exact coverage bitmap. This includes LR/SC,
AMOs and the two CSR branches as well as ordinary decoded blocks. -/

namespace M0.Runtime.Simulation
open MachCSL LeanRV64D M0.Early Replay

set_option maxHeartbeats 5000000
set_option maxRecDepth 65536

variable (R : Simulation)

theorem update (u : Atomic.Update) : R.respects u.run := by
  rintro ⟨r,m⟩ ⟨r',t⟩ pf s ⟨he,hm⟩ h
  change r = r' at he
  subst r'
  simp only [Atomic.Update.run] at h ⊢
  split at h
  · rename_i accepted
    rw [ite_eq_left accepted]
    obtain ⟨⟨w,m'⟩,access,ok⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t',h',rel⟩ := R.access hm access
    rw [h', Option.bind_some]
    dsimp only at ok ⊢
    split at ok
    · rename_i hw
      rw [ite_eq_left hw]
      cases ok
      exact ⟨_,rfl,rfl,rel⟩
    contradiction
  contradiction

private theorem pureUpdate (pc : PAddr) (f : RegMap → RegMap) :
    R.respects (fun s => some (pc, ⟨f s.regs, s.mem⟩)) := by
  rintro s t pf u ⟨he,hm⟩ h
  cases h
  exact ⟨_,rfl,congrArg f he,hm⟩

/-- Keep this proof independent of the link order. The equality below
checks the actual pieces, including the execution semantics. -/
private def exceptional : List Piece :=
  [Atomic.cpuStatus, Atomic.logStatus, Atomic.isa, Atomic.apOnce, Atomic.serial,
   Atomic.earlyAlloc, Atomic.allocator, Atomic.logger, Atomic.commandOnce]

private theorem special :
    (Coverage.entries program).filter (fun b => b.sites.isNone) =
      ((Coverage.entries program).filter (fun b => b.sites.isNone)).filterMap
        (fun b => exceptional.find? (fun a => a.pc == b.pc)) := by
  kernel_rfl

theorem piece (bank : RamBank) {b : Piece} (hb : b ∈ Coverage.entries program) :
    R.respects (b.run bank) := by
  cases hx : b.sites with
  | some xs =>
    have eq := b.agrees
    rw [hx] at eq
    intro s t pf u rel h
    rw [eq] at h ⊢
    exact R.block bank _ _ rel h
  | none =>
    have h : b ∈ (Coverage.entries program).filter (fun p => p.sites.isNone) :=
      List.mem_filter.mpr ⟨hb, show b.sites.isNone = true by rw [hx]; rfl⟩
    rw [special] at h
    obtain ⟨_, _, found⟩ := List.mem_filterMap.mp h
    have member : b ∈ exceptional := List.mem_of_find?_eq_some found
    simp only [exceptional, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact @pureUpdate R _ (fun r => r.set 10 0)
    · exact @pureUpdate R _ (fun r => r.set 9 0)
    all_goals exact @update R _

theorem step (bank : RamBank) (pc : PAddr) :
    R.respects (program.step bank pc) := by
  intro s t pf u rel h
  unfold Program.step at h ⊢
  cases e : program.lookup pc with
  | none => simp [e] at h
  | some b =>
    rw [e, Option.bind_some] at h
    exact R.piece bank (Coverage.entry e) rel h

theorem track {bank : RamBank} {pc pf : PAddr} {s t u : State}
    {m last : Coverage.Seen} {n : Nat}
    (rel : R.holds s t)
    (run : Coverage.track program bank pc s m n = some ((pf,u),last)) :
    ∃ v, Coverage.track program bank pc t m n = some ((pf,v),last) ∧ R.holds u v := by
  induction n generalizing pc s t m with
  | zero =>
    simp only [Coverage.track, Option.some.injEq, Prod.mk.injEq] at run
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := run
    exact ⟨t,rfl,rel⟩
  | succ n ih =>
    rw [Coverage.track] at run ⊢
    obtain ⟨⟨dest,mid⟩, first, tail⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨v,up,rel'⟩ := R.step bank pc rel first
    rw [up, Option.bind_some]
    exact ih rel' tail

theorem run {bank : RamBank} {pc pf : PAddr} {s t u : State} {n : Nat}
    (rel : R.holds s t) (exec : program.run bank pc s n = some (pf,u)) :
    ∃ v, program.run bank pc t n = some (pf,v) ∧ R.holds u v := by
  rw [← Coverage.erase _ _ _ _ Coverage.Seen.empty] at exec
  obtain ⟨⟨pair,last⟩, h, eq⟩ := Option.map_eq_some_iff.mp exec
  change pair = _ at eq
  subst pair
  obtain ⟨v,hv,rel'⟩ := R.track rel h
  refine ⟨v,?_,rel'⟩
  rw [← Coverage.erase _ _ _ _ Coverage.Seen.empty, hv]
  rfl

end M0.Runtime.Simulation
