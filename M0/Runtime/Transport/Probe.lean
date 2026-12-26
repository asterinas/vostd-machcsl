import M0.Runtime.Uniform

/-! Successful search through a partial view determines the exact same
number of blocks and distinct PCs on the concrete input. -/
namespace M0.Runtime.Input
open MachCSL LeanRV64D M0.Early

theorem probe_simulation {cfg : BootConfig} {s t : State} {budget n count : Nat}
    (R : Simulation) (rel : R.holds s t) (cert : probe cfg s budget = some (n,count)) :
    probe cfg t budget = some (n,count) := by
  unfold probe at cert ⊢
  obtain ⟨hit,search,ok⟩ := Option.bind_eq_some_iff.mp cert
  split at ok
  · rename_i h
    obtain ⟨bound,run⟩ := Coverage.search_sound search
    rw [Coverage.run_track] at run
    obtain ⟨v,exec,rel'⟩ := R.track rel run
    have rep := report_iff.mpr (R.report rel' (report_iff.mp h))
    rw [← Coverage.run_track] at exec
    rw [Coverage.search_complete terminal exec bound]
    change (if report cfg v then
      some (hit.blocks,Find.pcs.length + Coverage.count program hit.seen) else none) = _
    rw [ite_eq_left rep]
    exact ok
  contradiction

theorem probe_firmware (cfg : BootConfig) (fw : Nat) (s : State) (budget : Nat) :
    probe {cfg with firmwareBytes := fw} s budget = probe cfg s budget := rfl

end M0.Runtime.Input
