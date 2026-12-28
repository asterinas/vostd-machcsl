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
example {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] :
    decodesAll32 (GF := GF) 0x00100513#32
      (.ITYPE (1#12, .Regidx 0#5, .Regidx 10#5, .ADDI)) := by
  apply decodesAll32_bridge <;> with_unfolding_all rfl

/- At the public interface, the mode fixes both the CSR and the exact
S-stage function applied to a full-width VPN in the Sail model. -/
example (root : BitVec 44) :
    satpOf .kpt root = 8#4 ++ 0#16 ++ root ∧
    satpOf (.paged .sv48) root = 9#4 ++ 0#16 ++ root ∧
    satpOf (.paged .sv57) root = 10#4 ++ 0#16 ++ root := ⟨rfl, rfl, rfl⟩

example (root : BitVec 44) (vpn : BitVec 36) (acc : MemoryAccessType mem_payload) :
    PagingMode.sv48.pt_walk vpn acc .Supervisor false false root PagingMode.sv48.rootLevel false () =
      Functions.pt_walk 48 vpn acc .Supervisor false false root 3 false .S_Stage () := rfl

example (root : BitVec 44) (vpn : BitVec 45) (acc : MemoryAccessType mem_payload) :
    PagingMode.sv57.pt_walk vpn acc .Supervisor false false root PagingMode.sv57.rootLevel false () =
      Functions.pt_walk 57 vpn acc .Supervisor false false root 4 false .S_Stage () := rfl

section

-- A relocated bank ending exactly at the physical limit. Neither the
-- low Sv39 identity map nor the kernel's TOR setup is assumed by reset.
local instance : Board where
  hw := ⟨256, ⟨2^56 - 2^31, 2^31⟩⟩
  compatible := ⟨⟨by decide, by decide, ⟨by decide, by decide⟩, by decide⟩,
    by decide, by decide, by decide⟩

example : machine.plicFits := machine.plicFits_iff.mpr (by decide)
example : ¬(MachineConfig.mk 257 machine.ram).plicFits :=
  fun h => absurd ((MachineConfig.plicFits_iff _).mp h) (by decide)

example (gen : Nat) : (powerFork gen).length = 256 + DevId.all.length :=
  powerFork_length gen

example (img : BootImage) (g : GState) (cpu : CPU) :
    (bootWitness img g).m.regs cpu .PC = 0xffffff80000000#64 ∧
    matching_pma_region ((bootWitness img g).m.regs cpu .pma_regions)
      (.Physaddr 0xfffffffffffffc#64) 4 = some ramRegion ∧
    matching_pma_region ((bootWitness img g).m.regs cpu .pma_regions)
      (.Physaddr 0xfffffffffffffc#64) 8 ≠ some ramRegion := by
  have hb := (bootShape_bootWitness img g).2.2.1
  refine ⟨(bootFacts_resetRegsRun hb cpu).1 .PC resetVector rfl, ?_, ?_⟩
  · exact hb.pma_match cpu (by decide) (by decide) (by decide)
  · exact mt (hb.pma_iff cpu _ _ (by decide) (by decide)).mp (by decide)

end

#print axioms MachCSL.default_pma
#print axioms MachCSL.reference_reset
#print axioms MachCSL.boot_check_pma
#print axioms MachCSL.bootFacts.pma_match
#print axioms MachCSL.bootFacts.pma_iff
#print axioms MachCSL.Plic.claim_address
#print axioms MachCSL.riscvPowerAdequacy
