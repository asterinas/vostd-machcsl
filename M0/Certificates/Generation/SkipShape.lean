import M0.Certificates.Checks.SkipShape.Link
import M0.Certificates.Generation.NameBytes

/-! Discover repeated siblings while following a search. Reuse an
imported body immediately. Generate a new proof only when a second
sibling also matches. Validate the loads even for identical names. -/
namespace M0.Runtime.Reloc.Pattern
open MachCSL M0.Early Family Family.Queries

deriving instance Lean.ToExpr for SkipFrame
deriving instance Lean.ToExpr for SkipShape

namespace SkipShape

variable [Stack.Window]

/-- Look for another sibling after this one. Unsupported layouts or
long calls simply use the smaller verified segments. -/
def generate (dt : File) (h : Mask) (d : Data) (c : Cut) (budget : Nat) : Option SkipShape := do
  let .ptr addr := c.model.regs 18 | none
  let .lit left := c.model.regs 10 | none
  let .lit cursor := c.model.regs 8 | none
  let .lit ra := c.model.regs 1 | none
  let .lit sp := c.model.regs 2 | none
  let base := addr.toNat
  let stop ← skip dt (base+left.toNat) base 0 (min budget (left.toNat/4))
  guard (Fdt.word dt stop == 1)
  let f : SkipFrame := ⟨offset sp,offset cursor,ra,base%8,stop-base+4⟩
  let p ← f.inputs dt c
  let name ← Fdt.cstr dt (base+4) (stop-base-4)
  let (n,buckets,final) ← (NameBytes.collect d p d.writable f.initial (budget+1)
    (fun _ pc => pc == ra) (some (f.alignment,name.length))).toOption
  let x : SkipShape := ⟨f,n,buckets,final⟩
  guard (0 < n && (x.applyAt dt h d c).isSome)
  return x

/-- Keep the first occurrence as ordinary cuts until a sibling confirms
that its symbolic code will be useful. -/
structure Candidates where
  pending : List SkipShape := []
  shared : List SkipShape := []

def Candidates.next (xs : Candidates) (dt : File) (h : Mask) (d : Data) (c : Cut)
    (budget : Nat) (known : SkipShape → Bool) : Candidates × Option (Nat × Cut) := Id.run do
  if let some q := find dt h d c xs.shared then return (xs,some q)
  for x in xs.pending, i in [:xs.pending.length] do
    if let some t := x.applyAt dt h d c then
      if x.checked then
        return (⟨xs.pending.eraseIdx i,x :: xs.shared⟩,some (x.blocks,t))
  if let some x := generate dt h d c budget then
    if known x && x.checked then
      return ({xs with shared := x :: xs.shared},(x.applyAt dt h d c).map (x.blocks,·))
    return ({xs with pending := x :: xs.pending},none)
  return (xs,none)

end SkipShape
end M0.Runtime.Reloc.Pattern
