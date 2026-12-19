import LeanRV64D.Defs

/-! Platform hooks for the ArchSem model. The terminal is not part of our
machine state. A terminal read is unsupported. A random value is a finite
choice. As in the proof model, the LR/SC predicates remain opaque. -/

namespace LeanRV64D

def plat_term_write {α} (_ : α) : SailM Unit := pure ()
def plat_term_read (_ : Unit) : SailM String := throw .Unreachable

def load_reservation (_ : physaddrbits) (_ : Nat) : SailM Unit := pure ()
def cancel_reservation (_ : Unit) : SailM Unit := pure ()
opaque match_reservation : physaddrbits → Bool
opaque valid_reservation : Unit → Bool

def get_16_random_bits (_ : Unit) : SailM (BitVec 16) :=
  Sail.ArchSem.PreSail.undefined_bitvector 16

def sys_enable_experimental_extensions (_ : Unit) : Bool := false

end LeanRV64D
