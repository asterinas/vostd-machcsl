import LeanRV64D.SpecializationArchSem
import MachCSL.TsoMem

namespace MachCSL.ArchSem

variable [platform : Board]
open Sail.ArchSem

abbrev Event := (Except (Sail.Error LeanRV64D.exception) InstructionEffect) ⊕ FinChoice

/-- The LeanRV64D model has a single physical address space and no memory tags. -/
def request (kind : LeanRV64D.access_kind) (pa : PAddr) (n : Nat) : MemRequest :=
  ⟨kind, pa, (), n, 0⟩

def read (k : LeanRV64D.access_kind) (pa : PAddr) (n : Nat) :
    LeanRV64D.SailM (Except Unit (BitVec (8 * n) × BitVec 0)) :=
  .impure (.inl (.ok (.memRead (request k pa n)))) .pure

def write (k : LeanRV64D.access_kind) (pa : PAddr) (n : Nat) (w : BitVec (8 * n)) :
    LeanRV64D.SailM (Except Unit Unit) :=
  .impure (.inl (.ok (.memWrite (request k pa n) w 0))) .pure

end MachCSL.ArchSem
