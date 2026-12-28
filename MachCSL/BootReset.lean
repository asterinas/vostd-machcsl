import MachCSL.Lang
import MachCSL.BootInitModel

/-! The power-on relation accepts any initial register file for which the
generated V2 initialization and reset complete. Give a concrete witness
for each hart so that the power thread can always turn the machine on. -/

namespace MachCSL

variable [platform : Board]

open Sail
open Sail.ArchSem (FreeM InstructionEffect)
open LeanRV64D LeanRV64D.Functions

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

/-- Rocq `exec_init_boot_requirements`: a0/a1 are not reset facts, so the
firmware step keeps `bootPost`. -/
theorem bootFin_init_boot_requirements (hid : BitVec 64) (pma : List PMA_Region) (initial f : BootRegs)
    (hp : bootPost hid pma initial f) :
    BootFin (fun _ f' => bootPost hid pma initial f') (init_boot_requirements ()) f := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24⟩ := hp
  boot_peel
  refine bootFin_pure _ _ _
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals boot_lk
  all_goals first | rfl | assumption

theorem bootProg_eq (hid : BitVec 64) :
    bootProg hid = (do boardInit hid; init_model ""; init_boot_requirements ()) := by
  unfold bootProg boardInit
  simp only [bind_assoc]

theorem bootFin_bootProg (hid : BitVec 64) (initial : BootRegs) :
    BootFin (fun _ f' => bootPost hid bootPMA initial f') (bootProg hid) initial := by
  rw [bootProg_eq]
  refine bootFin_seq _ _ _ _ _ (bootFin_boardInit hid initial) ?_
  rintro - f₁ hb
  refine bootFin_seq _ _ _ _ _ (bootFin_init_model hid initial f₁ hb) ?_
  rintro - f₂ hp
  exact bootFin_init_boot_requirements hid bootPMA initial f₂ hp

/-- The reset proof is uniform in the number of hardware threads. -/
theorem bootRun_succeeds {cores : Nat} (cpu : Fin cores) :
    (bootRun (bootProg (bootHid cpu)) bootSeed).isSome = true := by
  obtain ⟨_, _, h, _⟩ := bootFin_bootProg (bootHid cpu) bootSeed
  rw [h]; rfl

private theorem land_of_some {α : Type} (r : Option (Unit × α)) (f : α)
    (h : r.isSome = true) : r = some ((), (r.map (·.2)).getD f) := by
  cases r with
  | none => contradiction
  | some x => rcases x with ⟨⟨⟩, x⟩; rfl

seal bootRun bootProg bootSeed in
theorem bootRun_bootLand {cores : Nat} (cpu : Fin cores) :
    bootRun (bootProg (bootHid cpu)) bootSeed = some ((), bootLand cpu) :=
  land_of_some (bootRun (bootProg (bootHid cpu)) bootSeed) bootSeed (bootRun_succeeds cpu)


private theorem witness_of_run (image : BootImage) (g : GState) (files : CPU → RegFile)
    (hr : ∀ cpu, ∃ f₀, bootRun (bootProg (bootHid cpu)) f₀ = some ((), files cpu)) :
    bootShape image g
      { m := ⟨files, machine.ram.imgFlat (machine.ram.bootImage image), [], fun _ => 0, fun _ => 0,
          fun _ => HRead.zero, fun _ => none, g.m.devs.reset, fun _ => DevRt.init, fun _ => none, fun _ => none⟩,
        gen := g.gen, pow := true } :=
  ⟨rfl, rfl, ⟨rfl, rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩, hr, fun _ => rfl, fun _ => rfl⟩, rfl⟩

theorem bootShape_bootWitness (image : BootImage) (g : GState) :
    bootShape image g (bootWitness image g) := by
  unfold bootWitness
  exact witness_of_run image g bootLand (fun cpu =>
    Exists.intro bootSeed (bootRun_bootLand cpu))

end MachCSL
