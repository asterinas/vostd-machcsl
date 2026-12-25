import MachCSL.MachineConfig

/-! The reference board for existing clients. MachCSL itself is compiled
without a fallback board, so its proofs must work uniformly. -/
namespace MachCSL

instance (priority := low) referenceBoard : Board := ⟨bootMachine,MachineConfig.reference⟩

instance referenceLowRam : LowRam := ⟨by decide⟩

end MachCSL
