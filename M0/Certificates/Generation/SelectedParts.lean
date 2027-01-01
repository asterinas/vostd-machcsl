import M0.Certificates.Generation.Selected

/-! Bound the number of blocks in one kernel reduction. The caller
can retain a known terminal cut or propose a fresh one. The existing
proof checks each transition including the last one. -/
namespace M0.Runtime.Reloc
open MachCSL Family Family.Queries

def proposeParts [Stack.Window] {h : Mask} {d : Data} (rule : Segments.Rule h d)
    (start : Cut) (blocks limit : Nat) (terminal : Option Cut := none) :
    Except String Feature.Pieces := do
  if limit == 0 then throw "the requested block count must be positive"
  let mut c := start
  let mut parts := #[]
  let mut left := blocks
  -- A write checks for overlap with every known stack cell. Deep
  -- subtrees can leave hundreds of facts in the caller's frame.
  -- Keep the work per reduction comparable as the frame grows.
  for _ in [:blocks] do
    let take := min limit (max 80 (80000 / (c.cells.length + 1)))
    if left ≤ take then break
    let some q := Segments.advance rule c take
      | throw s!"unsupported intermediate cut at {c.pc}"
    parts := parts.push (take,q)
    c := q
    left := left - take
  let some t := terminal <|> Segments.advance rule c left
    | throw s!"unsupported final cut at {c.pc}"
  return (parts.push (left,t)).toList

namespace Feature.Mixed.Selected

private def refinePieces (img : Image) (src : File) (limit : Nat)
    (start : Cut) (xs : Pieces) : Except String Pieces := do
  let rule := Segments.names src (data img src) (mask := probeMask src)
  let mut c := start
  let mut parts := #[]
  for (n,t) in xs do
    parts := parts ++ (← proposeParts rule c n limit (some t)).toArray
    c := t
  return parts.toList

/-- Retain the original register states on both sides of each shared
scan. Only intervening machine paths can acquire more cuts. -/
def partition (p : Selected) (img : Image) (src : File) (limit : Nat)
    (start : Cut := Feature.start) : Except String Selected := do
  let mut c := start
  let mut visits := #[]
  for v in p.visits do
    let before ← refinePieces img src limit c v.before
    visits := visits.push {v with before}
    c := v.scan.out
  let tail ← refinePieces img src limit c p.tail
  return {p with visits := visits.toList, tail}

end Feature.Mixed.Selected
end M0.Runtime.Reloc
