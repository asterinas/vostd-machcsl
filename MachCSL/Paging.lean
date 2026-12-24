/-
The RV64 paged translation modes used by MachCSL. Physical page numbers
and PTEs have the same width in all three modes.
-/
import LeanRV64D.Types

namespace MachCSL

inductive PagingMode where
  | sv39 | sv48 | sv57
  deriving DecidableEq, Repr, Inhabited

namespace PagingMode

-- Keeping the lower bound visible to reduction makes Sail's dependent
-- choice of 22- or 44-bit PPNs reduce to 44 even for an abstract mode.
abbrev width (m : PagingMode) : Nat :=
  (match m with | .sv39 => 0 | .sv48 => 9 | .sv57 => 18) + 39

abbrev vpnBits (m : PagingMode) := m.width - 12

def rootLevel : PagingMode → Nat
  | .sv39 => 2
  | .sv48 => 3
  | .sv57 => 4

def satpCode : PagingMode → BitVec 4
  | .sv39 => 8#4
  | .sv48 => 9#4
  | .sv57 => 10#4

def satpMode : PagingMode → LeanRV64D.SATPMode
  | .sv39 => .Sv39
  | .sv48 => .Sv48
  | .sv57 => .Sv57

/-- The kernel uses ASID zero. -/
def satp (m : PagingMode) (root : BitVec 44) : BitVec 64 := m.satpCode ++ 0#16 ++ root

def vpnOf (m : PagingMode) (va : BitVec 64) : BitVec m.vpnBits :=
  BitVec.extractLsb' 12 m.vpnBits va

def canonical (m : PagingMode) (va : BitVec 64) : Prop :=
  BitVec.signExtend 64 (BitVec.extractLsb' 0 m.width va) = va

instance (m : PagingMode) (va : BitVec 64) : Decidable (m.canonical va) := by
  unfold canonical
  infer_instance

theorem vpnBits_eq (m : PagingMode) : m.vpnBits = (m.rootLevel + 1) * 9 := by
  cases m <;> rfl

theorem vpnBits_le (m : PagingMode) : m.vpnBits ≤ 47 := by cases m <;> decide

end PagingMode
end MachCSL
