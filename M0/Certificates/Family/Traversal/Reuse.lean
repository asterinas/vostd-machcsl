import M0.Certificates.Family.Traversal.Fields.Link

/-! The original equal-mask interface is the special case in which
the source execution has no extra fields to protect. -/
namespace M0.Runtime.Reloc.Family.Traversal
open MachCSL M0.Early M0.Mapped Fields Queries

set_option maxHeartbeats 4800000
set_option maxRecDepth 65536

variable {img : Image} {src dt : File} {n m : Nat}

private theorem walk_eq (img : Image) (src : File) (xs : List Child.Item) (first : Bool) :
    Fields.children img src [] xs first = Family.walk img src xs first := by
  induction xs generalizing first with
  | nil => rfl
  | cons x xs ih =>
    rw [Fields.children,Family.walk,ih]
    dsimp only [Fields.step,Family.child]
    erw [Segments.run_eq]
    rfl

def asCache (t : Traversal img src n) : Cache img src [] where
  blocks := t.memoryBlocks
  route := t.route
  ram := by
    letI : Stack.Window := .deep
    dsimp only [Fields.memory]
    erw [Segments.run_eq]
    exact t.memory
  entry := by
    dsimp only [Fields.processors]
    erw [Segments.run_eq]
    exact t.cpus
  walk := by rw [walk_eq]; exact t.children

/-- Use the same checked proposal as a cache with no extra fields. -/
def derive (img : Image) (dt : File) (m : Nat) (t : Traversal img src n) :
    Option (Traversal img dt m) :=
  t.asCache.derive img dt m

/-- The target may have a different number of selected harts. Read
each CPU's status and properties again for the new metadata proof. -/
def retarget (t : Traversal img src n)
    (a : Agreement (scanMask src) src dt) (same : scanMask dt = scanMask src)
    (field : bankSignature dt = bankSignature src)
    (cpu : metadata img dt (schedule img dt t.route.children) m = true) :
    Traversal img dt m :=
  t.asCache.retarget ⟨a,by rw [same]; exact fun _ _ h => h,field⟩ cpu

end M0.Runtime.Reloc.Family.Traversal
