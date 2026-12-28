import M0.Boot.Paging.Bare

/-! Composition of verified Bare-mode instruction rows. The ELF check is
separate so changes to the binary do not force a rebuild of the proofs. -/

namespace M0.Bare
open MachCSL LeanRV64D LeanRV64D.Functions Iris Iris.BI Iris.ProofMode

set_option maxHeartbeats 2000000
set_option maxRecDepth 65536

def matchesELF (img : Image) (pc : Addr) : List Row → Bool
  | [] => true
  | i :: tail => img.word pc.toNat == i.word && matchesELF img (i.npc pc) tail

variable [platform : Board]

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]

def text (img : Image) (pc : Addr) : List Row → IProp GF
  | [] => iprop(emp)
  | i :: tail => iprop(imgBytes pc 4 (img.word pc.toNat) ∗ text img (i.npc pc) tail)

end M0.Bare
