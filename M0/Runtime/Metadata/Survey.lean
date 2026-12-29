import M0.Runtime.Metadata.Boot

/-! Separate the proof at the AP call from optional PC counting.
The count is total. Any default in the observation is proved unreachable
by the symbolic suffix theorem. -/

namespace M0.Runtime
open MachCSL LeanRV64D M0.Early M0.Regions.Normalize

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace Metadata

def countSteps (b : BootConfig) (s : State) (m : Coverage.Seen) (steps : Nat) : Nat :=
  match Coverage.track program b.ram Allocation.invoke s m steps with
  | some (_,last) => Find.pcs.length + Coverage.count program last
  | none => 0

def countAfter (b : BootConfig) (s : State) (m : Coverage.Seen) :=
  countSteps b s m (suffixBlocks b)

def survey (b : BootConfig) (s : State) (budget : Nat) : Option (Nat × Nat) := do
  let hit ← Coverage.search program b.ram KA.nodeFind Allocation.invoke s budget
  if Arguments b hit.state then some (hit.blocks,countAfter b hit.state hit.seen)
  else none

theorem survey_first (b : BootConfig) (s : State) (budget : Nat) :
    (survey b s budget).map Prod.fst = untilCall b s budget := by
  unfold survey untilCall
  cases Coverage.search program b.ram KA.nodeFind Allocation.invoke s budget with
  | none => rfl
  | some hit => simp only [bind,Option.bind]; split <;> rfl

private theorem met {b : BootConfig} {s : State} {n count budget : Nat}
    (cert : survey b s budget = some (n,count)) :
    ∃ hit, Coverage.search program b.ram KA.nodeFind Allocation.invoke s budget = some hit ∧
      Arguments b hit.state ∧ hit.blocks = n ∧ countAfter b hit.state hit.seen = count := by
  unfold survey at cert
  obtain ⟨hit,found,ok⟩ := Option.bind_eq_some_iff.mp cert
  by_cases args : Arguments b hit.state
  · simp only [ite_eq_left args,Option.some.injEq,Prod.mk.injEq] at ok
    exact ⟨hit,found,args,ok⟩
  rw [ite_eq_right args] at ok
  contradiction

private theorem counted {b : BootConfig} {s t : State} {hit : Coverage.Hit} {budget steps : Nat}
    (first : Coverage.run program b.ram KA.nodeFind s hit.blocks =
      some ((Allocation.invoke,hit.state),hit.seen))
    (last : program.run b.ram Allocation.invoke hit.state steps = some (KA.fmtWrite,t))
    (rep : Report b t) (enough : hit.blocks + steps ≤ budget) :
    Input.probe b s budget = some (hit.blocks + steps,countSteps b hit.state hit.seen steps) := by
  rw [← Coverage.erase _ _ _ _ hit.seen] at last
  obtain ⟨⟨pair,m⟩,final,eq⟩ := Option.map_eq_some_iff.mp last
  change pair = _ at eq
  subst pair
  have run : Coverage.run program b.ram KA.nodeFind s (hit.blocks + steps) =
      some ((KA.fmtWrite,t),m) := by
    rw [Coverage.run_track,Coverage.track_add,← Coverage.run_track,first]
    exact final
  unfold Input.probe
  rw [Coverage.search_complete terminal run enough]
  have e : countSteps b hit.state hit.seen steps = Find.pcs.length + Coverage.count program m := by
    unfold countSteps
    rw [final]
  rw [e]
  simp [report_iff.mpr rep]

theorem surveyed {b : BootConfig} {s : State} {n count budget : Nat}
    (p : Allocation.Plan b) (bound : metaStart b ≤ Allocation.linearLimit)
    (space : Allocation.Space b s.mem) (cert : survey b s budget = some (n,count))
    (enough : n + suffixBlocks b ≤ budget) :
    Input.probe b s budget = some (n + suffixBlocks b,count) := by
  obtain ⟨hit,found,args,rfl,rfl⟩ := met cert
  have first := (Coverage.search_sound found).2
  have exec : program.run b.ram KA.nodeFind s hit.blocks =
      some (Allocation.invoke,hit.state) := by rw [← Coverage.run_eq,first]; rfl
  obtain ⟨t,last,rep,_⟩ := complete p bound (space.transport (Allocation.runShape exec)) args
  exact counted (hit := hit) first last rep enough

end Metadata

namespace Input
open Metadata View M0.Rust.PostFdt

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw)

theorem spaceRestricted (img : Image) (xs : Pieces)
    (sep : View.separated (restrict xs (i.commonStart img)).mem) :
    Allocation.Space i.config (restrict xs (i.commonStart img)).mem := by
  constructor
  · exact sep
  all_goals rw [i.commonStart_eq img 0]
  · refine View.available_cons.mpr (.inl ?_)
    simp only [Interval.inside,area]
    decide +kernel
  · refine ⟨⟨savePA.toNat,72⟩,?_,by unfold Interval.inside; decide +kernel⟩
    simp [restrict,tailBody,area]
  -- Restriction replaces only the DTB span. All three BSS gaps remain.
  case' gaps =>
    intro idx
    have cases : idx = 0 ∨ idx = 1 ∨ idx = 2 := by omega
    rcases cases with rfl | rfl | rfl
  all_goals
    refine ⟨_,?_,show Interval.inside _ _ from ⟨Nat.le_refl _,Nat.le_refl _⟩⟩
    simp [restrict,tailBody,area]

def surveyTemplate (xs : Pieces) (img : Image) (budget : Nat) : Option (Nat × Nat) :=
  let s := i.commonStart img
  let u := restrict xs s
  if valid xs pa dt = true ∧ View.separated u.mem ∧ View.separated s.mem then
    survey i.config u budget
  else none

variable {img : Image} {xs : Pieces} {budget n count : Nat}

theorem survey_call (cert : i.surveyTemplate xs img budget = some (n,count)) :
    i.callTemplate xs img budget = some n := by
  unfold surveyTemplate at cert
  unfold callTemplate
  dsimp only at cert ⊢
  split at cert
  · rename_i ok
    rw [ite_eq_left ok,← survey_first,cert]
    rfl
  contradiction

theorem survey_format (h : Geometry.Suitable i.config) (mapped : pa.toNat + 40 ≤ 2^39)
    (cert : i.surveyTemplate xs img budget = some (n,count))
    (enough : n + suffixBlocks i.config ≤ budget) :
    i.template xs img budget = some (n + suffixBlocks i.config,count) := by
  unfold surveyTemplate at cert
  unfold template
  dsimp only at cert ⊢
  split at cert
  · rename_i ok
    rw [ite_eq_left ok]
    exact surveyed (i.plan h) (i.linearBound (i.plan h) mapped)
      (i.spaceRestricted img xs ok.2.1) cert enough
  contradiction

end Input
end M0.Runtime
