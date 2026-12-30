import M0.Certificates.Checks.Instance

/-! Bind one symbolic positive ASCII byte per observed position.
Even indices address structure data, odd indices the strings block.
All other axes retain their original bounds and relationships. -/
namespace M0.Runtime.Reloc.Pattern
open MachCSL M0.Early

namespace Params

private def byteDelta (p : Params) (dt : File) (axis : Axis) : Axis → Nat
  | .unitByte i =>
    let src := if i % 2 = 0 then axis else Axis.names
    min (dt.byte (p.delta src + i / 2) - 1) 126
  | a => p.delta a

/-- Actual observation checks reject a symbol at a NUL, a high byte
or an incorrect address. No encoding property is assumed here. -/
def withBytes (p : Params) (dt : File) (axis : Axis) : Params where
  delta := byteDelta p dt axis
  bound := by
    intro a
    cases a <;> first | exact p.bound _ | exact Nat.min_le_right _ _
  zero := p.zero
  aligned := by
    intro a eq
    rcases eq with rfl | rfl
    · exact p.aligned _ (.inl rfl)
    · exact p.aligned _ (.inr rfl)
  offsetAligned := p.offsetAligned
  structureEnd := p.structureEnd
  oppositeExtent := p.oppositeExtent
  fieldAligned := p.fieldAligned
  fieldEnd := p.fieldEnd
  oppositeRoom := p.oppositeRoom
  opposite := p.opposite
  oppositeNames := p.oppositeNames
  oppositeBytes := p.oppositeBytes
  strings := p.strings
  fits := p.fits

end Params
end M0.Runtime.Reloc.Pattern
