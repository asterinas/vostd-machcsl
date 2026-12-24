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

#print axioms MachCSL.riscvPowerAdequacy
