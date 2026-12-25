import MachCSL.Wp

namespace MachCSL.ArchSem

variable [platform : Board]
open Iris Iris.BI
open Sail.ArchSem (FreeM)

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]

/-- Sail can announce a store address before it supplies the value. Only
the subsequent write is allowed to modify the TSO history. -/
theorem swp_announce (cpu : CPU) (k : AK) (pa : PAddr) (n : Nat) (Φ : Unit → IProp GF) :
    ▷ Φ () ⊢ swp cpu (FreeM.impure (.inl (.ok (.memWriteAnnounce (request k pa n)))) .pure) Φ :=
  swp_silent cpu (.memWriteAnnounce (request k pa n)) ()
    (fun _ _ _ => ⟨fun h => ⟨rfl, h.2⟩, fun h => ⟨rfl, h.2⟩⟩) (fun _ _ h => h) Φ

end MachCSL.ArchSem
