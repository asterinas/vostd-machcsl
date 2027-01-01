import M0.Certificates.Generation.Mixed
import M0.Certificates.Family.Mixed.Selected.Link

/-! Propose the actual sequence of ISA scans, retaining the ELF's
running intersection in the caller's state. Each inner scan can be
reused at a distinct CPU offset. Unsupported symbolic cuts fall back
to an ordinary checked execution of the remaining blocks. -/
namespace M0.Runtime.Reloc.Feature.Mixed
open MachCSL Family

set_option maxHeartbeats 4400000
set_option maxRecDepth 32768

deriving instance Lean.ToExpr for Visit
deriving instance Lean.ToExpr for Selected

/-- The CPU classification and ISA scan lookup do not depend on how
the caller verifies the instructions between scans. -/
def Selected.search {α : Type} (img : Image) (src : File) (pool : Array Scan)
    (start : Cut) (nextPart : Cut → Bool → Except String (α × Cut)) :
    Except String (List Scan × List (α × ScanRef) × α × Masks) := do
  let some tree := Fdt.parse src | throw "invalid CPU tree"
  let h := probeMask src
  let mut book := #[]
  let mut c := start
  let mut visits := #[]
  for node in tree.children do
    if (Fdt.usableHart src node).isNone then continue
    let .ok (before,entry) := nextPart c true | break
    if entry.pc == Feature.stop then break
    let .ok (nextBook,ref) := lookupScan img src h entry book pool | break
    visits := visits.push (before,ref)
    book := nextBook
    c := ref.out
  let (tail,last) ← nextPart c false
  let some (.lit low) := Reloc.lookup 0x3cf0 8 last.cells | throw "missing low extension word"
  let some (.lit high) := Reloc.lookup 0x3cf8 8 last.cells | throw "missing high extension word"
  let masks := Masks.mk low high
  unless decide (FinalFor masks last) do throw s!"incomplete ISA return at {last.pc}"
  return ⟨book.toList,visits.toList,tail,masks⟩

def Selected.propose (img : Image) (src : File) (pool : Array Scan := #[])
    (start : Cut := Feature.start) : Except String Selected := do
  let rule := Queries.Segments.names src (data img src) (mask := probeMask src)
  let (book,visits,tail,masks) ← Selected.search img src pool start fun c probe =>
    if probe then traceTo rule c Isa.entry false
      (alternative := fun pc => pc == Scan.listEntry || pc == Feature.stop)
    else traceTo rule c Feature.stop false
  return ⟨book,visits.map (fun (path,ref) => ⟨path,ref⟩),tail,masks⟩

end M0.Runtime.Reloc.Feature.Mixed
