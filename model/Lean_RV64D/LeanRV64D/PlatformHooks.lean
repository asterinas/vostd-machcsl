import LeanRV64D.Defs

/-! Platform hooks for the ArchSem model. The terminal is not part of our
machine state. A terminal read is unsupported. A random value is a finite
choice. MachCSL handles reservations at physical memory events. -/

namespace LeanRV64D

def plat_term_write {α} (_ : α) : SailM Unit := pure ()
def plat_term_read (_ : Unit) : SailM String := throw .Unreachable

/-- The reserved read and conditional write have already updated the
hart's reservation when these trailing notifications run. Reset clears
all reservations at power-on. This board disables cancellation on xRET. -/
def load_reservation (_ : physaddrbits) (_ : Nat) : SailM Unit := pure ()
def cancel_reservation (_ : Unit) : SailM Unit := pure ()

/-- Always issue a checked SC to the memory system. The ArchSem write
response carries success or failure at commit time. -/
def match_reservation (_ : physaddrbits) : Bool := true

/-- A tagged platform read samples the hart's live reservation for WRS. -/
def valid_reservation (_ : Unit) : SailM Bool :=
  .impure (.inl (.ok (.regRead .reservation_valid (some ())))) .pure

def get_16_random_bits (_ : Unit) : SailM (BitVec 16) :=
  Sail.ArchSem.PreSail.undefined_bitvector 16

def sys_enable_experimental_extensions (_ : Unit) : Bool := false

end LeanRV64D
