import M0.Certificates.Family.Mixed.ISA.Link

/-! A file whose enabled CPUs have different extension masks need not
admit a single common branch invariant. Record the selected path, and
keep the exact two mask words at its exit. The inner scans still have
the same relocatable proofs as an editable script. -/
namespace M0.Runtime.Reloc.Feature.Mixed
open MachCSL Family

set_option maxHeartbeats 4400000
set_option maxRecDepth 32768

structure Visit where
  before : Pieces
  scan : ScanRef

def Visit.blocks (v : Visit) := length v.before + v.scan.count

structure Selected where
  book : List Scan
  visits : List Visit
  tail : Pieces
  masks : Masks

namespace Selected

/-- The full stack flows through the four-block mask update between
visits. No value for the running intersection is assumed. -/
inductive Chain (img : Image) (src : File) (book : List Scan) (tail : Pieces) (masks : Masks) :
    Cut → List Visit → Prop where
  | done {c} (last : checked (probeMask src) (data img src) (FinalFor masks) c tail) :
      Chain img src book tail masks c []
  | more {c v vs} (head : checked (probeMask src) (data img src)
      (fun q => v.scan.check book img src (probeMask src) q = true) c v.before)
      (rest : Chain img src book tail masks v.scan.out vs) :
      Chain img src book tail masks c (v :: vs)

def valid (img : Image) (src : File) (p : Selected) : Prop :=
  p.book.all Scan.checked = true ∧ Chain img src p.book p.tail p.masks Feature.start p.visits

def blocks (p : Selected) := (p.visits.map Visit.blocks).sum + length p.tail

end Selected
end M0.Runtime.Reloc.Feature.Mixed
