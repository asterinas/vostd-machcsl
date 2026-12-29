import M0.Code.Elf

/-! Widths of the two independently sized fields in one FDT memory
tuple. A cell is a 32-bit big-endian word. The linked iterator handles
one or two cells for each field. -/
namespace M0.Runtime.Fdt

inductive Cells where
  | one
  | two
  deriving DecidableEq, Repr

def Cells.count : Cells → Nat
  | .one => 1
  | .two => 2

def Cells.bytes (c : Cells) := 4 * c.count

def Cells.decode : Nat → Option Cells
  | 1 => some .one
  | 2 => some .two
  | _ => none

structure Widths where
  address : Cells
  size : Cells
  deriving DecidableEq, Repr

def Widths.wide : Widths := ⟨.two,.two⟩
def Widths.length (w : Widths) := w.address.bytes + w.size.bytes

def Widths.ofCounts (a s : Nat) : Option Widths := do
  return ⟨← Cells.decode a,← Cells.decode s⟩

theorem Widths.decode (w : Widths) : ofCounts w.address.count w.size.count = some w := by
  rcases w with ⟨(_|_),(_|_)⟩ <;> rfl

end M0.Runtime.Fdt
