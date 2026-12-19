import MachCSL

open MachCSL LeanRV64D LeanRV64D.Functions

/- A single ADDI a0, zero, 1, independent of any kernel image. -/
private def image : BootImage := .ofBytes ramBase #[0x13, 0x05, 0x10, 0x00]

example (g : GState) (cpu : CPU) :
    (bootWitness image g).m.mem.readBytes (ifetchAgent cpu) 0 0x80000000#64 4 0x00100513#32 := by
  have hb := (bootShape_bootWitness image g).2.2.1
  intro j hj
  rw [hb.read]
  match j with
  | 0 | 1 | 2 | 3 => decide +kernel
  | _ + 4 => omega

example (σ : MState) (h : bootFacts image σ) (agent : Agent) :
    σ.mem.read agent 0 0x80000004#64 = some 0#8 ∧
    σ.mem.read agent 0 0x88000000#64 = none := by
  rw [h.read, h.read]
  decide +kernel

/- Use the actual Sail decoder to discharge both halves of the Iris rule. -/
unseal hartSupports currentlyEnabled in
example {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] :
    decodesAll32 (GF := GF) 0x00100513#32
      (.ITYPE (1#12, .Regidx 0#5, .Regidx 10#5, .ADDI)) := by
  apply decodesAll32_bridge <;> rfl

#print axioms MachCSL.riscvPowerAdequacy
