import MachCSL.Lang

/-! The power-on relation accepts any initial register file for which the
generated V2 initialization and reset complete. Give a concrete witness
for each hart so that the power thread can always turn the machine on. -/

namespace MachCSL

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem bootRun_succeeds :
    ∀ cpu : CPU, (bootRun (bootProg (bootHid cpu)) bootSeed).isSome = true := by
  unfold CPU NCPU
  decide +kernel

private theorem land_of_some {α : Type} (r : Option (Unit × α)) (f : α)
    (h : r.isSome = true) : r = some ((), (r.map (·.2)).getD f) := by
  cases r with
  | none => contradiction
  | some x => rcases x with ⟨⟨⟩, x⟩; rfl

seal bootRun bootProg bootSeed in
theorem bootRun_bootLand (cpu : CPU) :
    bootRun (bootProg (bootHid cpu)) bootSeed = some ((), bootLand cpu) :=
  land_of_some (bootRun (bootProg (bootHid cpu)) bootSeed) bootSeed (bootRun_succeeds cpu)

private theorem witness_of_run (image : BootImage) (g : GState) (files : CPU → RegFile)
    (hr : ∀ cpu, ∃ f₀, bootRun (bootProg (bootHid cpu)) f₀ = some ((), files cpu)) :
    bootShape image g
      { m := ⟨files, imgFlat (bootImage image), [], fun _ => 0, fun _ => 0,
          fun _ => HRead.zero, fun _ => none, g.m.devs.reset, fun _ => DevRt.init, fun _ => none, fun _ => none⟩,
        gen := g.gen, pow := true } :=
  ⟨rfl, rfl, ⟨rfl, rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩, hr, fun _ => rfl, fun _ => rfl⟩, rfl⟩

theorem bootShape_bootWitness (image : BootImage) (g : GState) :
    bootShape image g (bootWitness image g) := by
  unfold bootWitness
  exact witness_of_run image g bootLand (fun cpu =>
    Exists.intro bootSeed (bootRun_bootLand cpu))

end MachCSL
