import M0.Certificates.Family.Queries.Property.Name

/-! The property iterator in /chosen calls the same linked header
reader as the reservation lookup. Parameterize the live slices that
survive the first lookup while the next one traverses the CPU list. -/
namespace M0.Runtime.Reloc.Family.Queries.Chosen
open MachCSL Pattern

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

def direct [Stack.Window] (dt : File) (d : Data) (n : Nat) : Plan dt d n where
  apply c := Family.advance (scanMask dt) d c n
  sound h := h

/-- The call sites use different stacks and have different continuations.
In both, a successful tag check leads to the shared name scan. The
UTF-8 check and caller's comparison run on the actual name and registers. -/
def lookup [Stack.Window] (dt : File) (d : Data) (first : Bool)
    (text : d.text = Dtb.byte dt) (size : d.size = dt.size) :
    (xs : List Key) → Plan dt d (lookupBlocks first xs)
  | [] => direct dt d 0
  | k::ks =>
    let parse := Property.Name.throughNul dt d k.bytes text size
    let rest := asciiBlocks k.bytes.length (k.pos%8) + 13 + k.compareExtra first
    (((direct dt d 1).seq parse).seq (direct dt d rest)).seq (lookup dt d first text size ks)

/-- The first lookup takes one extra block to re-enter the search. -/
def firstLookup [Stack.Window] (dt : File) (d : Data)
    (text : d.text = Dtb.byte dt) (size : d.size = dt.size) (xs : List Key) :=
  (lookup dt d true text size xs).seq (direct dt d 1)

/-- A successful plan checks these proposals at every call boundary.
The saved value and key refer to the last property, irrespective of its
position in the chosen list. At the bridge the previous CPU still uses
the prior axis, and the root lookup no longer needs its outer axis. -/
def after (dt : File) (x : Names) (base : Params) (bridge : Bool) : Params :=
  let first := ((x.positions.map (·.chosen)).bind List.head?).getD default
  let pos := first.value.off - 12
  let field := ((x.positions.map (·.chosen)).bind List.getLast?).getD default
  let stop := field.value.off + Fdt.align4 field.value.len
  let left := Fdt.word dt 8 + Fdt.word dt 36 - stop
  {base with
    delta := fun
      | .payload => min field.value.len (2^32-512)
      | .tail => min field.value.off (2^32-512)
      | .tailRoom => min field.key.bytes.length (2^32-512)
      | .priorRoom => min field.key.pos (2^32-512)
      | .parentLen => min stop (2^32-512)
      | .prior => if bridge then base.delta .prior else 2^32-512-field.key.bytes.length
      | .outer => if bridge then min left (2^32-512) else base.delta .outer
      | .origin => if bridge then min (pos-356) (2^32-512) else min left (2^32-512)
      | .originalLen => if bridge then min (Fdt.word dt 12 - pos) (2^32-512)
                        else base.delta .originalLen
      | a => base.delta a
    bound := by
      intro a
      cases a <;> first | exact base.bound _ | exact Nat.min_le_right _ _ | skip
      all_goals cases bridge <;> first | exact base.bound _ | exact Nat.min_le_right _ _ | exact Nat.sub_le _ _
    aligned := by
      rintro _ (rfl|rfl)
      · exact base.aligned _ (.inl rfl)
      · exact base.aligned _ (.inr rfl)}

/-- Proposed stack slots for proof splitting at the next CPU walk.
They hold the chosen name, the first property and the remaining length.
The check at each split compares the whole cut including these slots. -/
def saved (dt : File) (x : Names) (c : Cut) : Cut :=
  let first := ((x.positions.map (·.chosen)).bind List.head?).getD default
  let pos := first.value.off - 12
  let left := Fdt.word dt 12 - pos
  {c with cells := c.cells.map fun cell =>
    let value := match cell.pos - 0xc000 with
      | 3544 | 16112 => Value.ptr (BitVec.ofNat 64 (pos-8))
      | 3568 | 16136 => .ptr (BitVec.ofNat 64 pos)
      | 3576 | 16144 => .lit (BitVec.ofNat 64 left)
      | _ => cell.value
    {cell with value}}

end M0.Runtime.Reloc.Family.Queries.Chosen
