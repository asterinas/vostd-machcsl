import M0.Certificates.Generation.ISA
import M0.Certificates.Generation.ISAScan
import M0.Certificates.Family.Mixed.Link

/-! Propose mixed ISA paths from the linked usable-hart calls. A fixed
status contributes just its selected path. An editable one gets both
paths or is kept fixed if their results do not join. -/
namespace M0.Runtime.Reloc.Feature.Mixed
open MachCSL M0.Mapped M0.Runtime.Reloc Family

set_option maxHeartbeats 4400000
set_option maxRecDepth 32768

deriving instance Lean.ToExpr for Masks
deriving instance Lean.ToExpr for ScanRef
deriving instance Lean.ToExpr for StatusWidth
deriving instance Lean.ToExpr for Choice
deriving instance Lean.ToExpr for Step
deriving instance Lean.ToExpr for Script

/-- Permit reuse across trees only after the actual cut and loads
have been checked. A collision between distinct candidates falls back
to local generation, independently of the order of module imports. -/
private def archived (pool : Array Scan) (img : Image) (dt : File) (h : Mask)
    (c : Cut) : Option (Scan × Cut) := do
  let (pos,size) ← Scan.arguments c
  let mut found := none
  for s in pool do
    if s.size != size || s.bias != pos % 8 then continue
    if let some q := s.applyAt img dt h c then
      guard found.isNone
      found := some (s,q)
  found

/-- A matching cache entry needs only a boundary and footprint check.
No step of the extension parser is replayed for the next CPU. -/
def lookupScan (img : Image) (dt : File) (h : Mask) (c : Cut) (book : Array Scan)
    (pool : Array Scan := #[]) : Except String (Array Scan × ScanRef) := do
  for s in book, i in [:book.size] do
    if let some q := s.applyAt img dt h c then
      return (book,⟨i,s.count,q⟩)
  if let some (s,q) := archived pool img dt h c then
    return (book.push s,⟨book.size,s.count,q⟩)
  let s ← Scan.generate img dt c
  let some q := s.applyAt img dt h c | throw "cannot bind the proposed ISA scan"
  return (book.push s,⟨book.size,s.count,q⟩)

private structure ProbeResult where
  book : Array Scan
  before : Pieces
  scan : Option ScanRef
  tail : Cut
  cpu : Masks
  resume : Cut
  back : Pieces
  right : Cut

/-- The register entry is also used for a short, empty legacy string.
Only the counter-only branch skips the intersection altogether. -/
private def masksOf (tail : Cut) (pos : Nat) : Except String Masks := do
  if tail.pc == Intersection.counterOnly then return Intersection.neutral
  let registers := tail.pc == Scan.listExit
  let some (.lit low) := if registers then some (tail.model.regs.get 19)
                         else Reloc.lookup (Isa.off+0x40) 8 tail.cells
    | throw s!"missing low ISA mask at {pos}"
  let some (.lit high) := if registers then some (tail.model.regs.get 25)
                          else Reloc.lookup (Isa.off+0x18) 8 tail.cells
    | throw s!"missing high ISA mask at {pos}"
  return ⟨low,high⟩

/-- No choice of a previous ISA word is trusted. This run supplies the
shape of the return cut. The proof checks its dependence on arbitrary
incoming extension words at the same time as the transition itself. -/
private def finish (img : Image) (src : File) (before : Pieces) (slot : Option ScanRef)
    (tail : Cut) (pos : Nat) (book : Array Scan) : Except String ProbeResult := do
  let cpu ← masksOf tail pos
  let some after := Intersection.transition img src tail .initial
    | throw s!"unsupported extension update at {pos}"
  let resume := strip after
  unless Pattern.ISA.same after
      (Intersection.arrival resume (cpu.meet .initial) (tail.pc == Intersection.counterOnly)) do
    throw s!"unrecognized extension stores at {pos}"
  let (back,right) ← traceTo (Queries.Segments.names src (framed img src)) resume stop false true
  return ⟨book,before,slot,tail,cpu,resume,back,right⟩

private def cached (img : Image) (src dt : File) (h : Mask) (c : Cut) (pos : Nat)
    (book pool : Array Scan) : Except String ProbeResult := do
  let (before,entry) ← traceTo (Queries.Segments.names dt (framed img dt) (mask := h)) c Isa.entry false
    (alternative := fun pc => pc == Scan.listEntry || pc == Intersection.counterOnly)
  if entry.pc == Intersection.counterOnly then return ← finish img src before none entry pos book
  let (book,ref) ← lookupScan img dt h entry book pool
  finish img src before (some ref) ref.out pos book

/-- For a path outside the symbolic instruction subset the same fixed
branch checker can still verify the full scan instruction by instruction. -/
private def inspect (img : Image) (src dt : File) (h : Mask) (c : Cut) (pos : Nat)
    (book pool : Array Scan) : Except String ProbeResult := do
  if let .ok path := cached img src dt h c pos book pool then return path
  let (before,tail) ← traceTo (Queries.Segments.names dt (framed img dt) (mask := h)) c Isa.exitPC false
    (alternative := fun pc => pc == Scan.listExit || pc == Intersection.counterOnly)
  finish img src before none tail pos book

def editableWidth (src : File) (prop : Fdt.Field) : Option StatusWidth := do
  let width ← StatusWidth.ofLength prop.len
  let value := Fdt.be src prop.off prop.len
  guard (value == width.value false || value == width.value true)
  return width

private def editable (img : Image) (src : File) (c : Cut) (pos : Nat)
    (width : StatusWidth) (last : Bool)
    (book pool : Array Scan) : Except String (Array Scan × Choice) := do
  let mask := branchMask src pos width
  let off := paint src pos false width
  let (skip,left) ← traceTo (Queries.Segments.names off (framed img off) (mask := mask)) c stop false true
  let r ← inspect img src (paint src pos true width) mask c pos book pool
  let out ← joinRound left r.right pos last
  return (r.book,⟨⟨pos,skip,r.before,r.resume,r.back,out⟩,r.scan,r.cpu,width⟩)

def propose (img : Image) (src : File) (pool : Array Scan := #[]) : Except String Script := do
  let some tree := Fdt.parse src | throw "invalid CPU tree"
  let (before,first) ← traceTo (Queries.Segments.names src (data img src)) start stop false true
  let entry := strip first
  unless covers first (invariant entry false) do throw "ISA seed masks missing"
  let mut c := entry
  let mut book := #[]
  let mut xs : Array Step := #[]
  let cpus := tree.children.filter (·.named "cpu")
  for node in cpus, i in [:cpus.length] do
    let field := node.get "status"
    let pos := (field.map (·.off)).getD 0
    if let some width := field.bind (editableWidth src) then
      if let .ok (nextBook,r) := editable img src c pos width (i + 1 == cpus.length) book pool then
        book := nextBook
        xs := xs.push (.choice r)
        c := r.out
        continue
    if (Fdt.usableHart src node).isSome then
      let r ← inspect img src src (probeMask src) c pos book pool
      book := r.book
      if let some ref := r.scan then
        let some (_,cut) := r.before.getLast? | throw "missing ISA entry cut"
        xs := xs.push (.span r.before cut) |>.push (.scan ref)
      else
        xs := xs.push (.span r.before r.tail)
      xs := xs.push (.intersect r.resume r.cpu) |>.push (.span r.back r.right)
      c := r.right
    else
      let (skip,left) ← traceTo (Queries.Segments.names src (framed img src) (mask := probeMask src))
        c stop false true
      xs := xs.push (.span skip left)
      c := left
  unless decide (Returned c) do throw s!"incomplete ISA return at {c.pc}"
  let p : Script := ⟨book.toList,before,entry,xs.toList⟩
  unless p.stable src do throw "the source needs at least one usable slot and stable status bytes"
  return p

end M0.Runtime.Reloc.Feature.Mixed
