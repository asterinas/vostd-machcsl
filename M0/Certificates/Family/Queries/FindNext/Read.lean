import M0.Certificates.Family.Queries.FindNext.Opening

/-! File-driven proof of a complete sibling search prefix and its machine-code execution. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipEnter.Function (Tree Agrees)
set_option maxHeartbeats 6400000
set_option maxRecDepth 65536

local instance readWindow : Stack.Window := .whole

variable {img : Image} {dt : File} {mask : Mask} {j k mid limit depth stop m fuel : Nat}
  {s : Model} {t : Cut}

variable {a : SiteInfo} {x : Opening} {lib : Library} {select : Nat → Bool}

/-- Recover the complete search prefix from the tree. The only
instruction checks are the opening and the comparison proofs shared by
the library. All descendants and all sibling cursor updates are inferred
from the current file. -/
theorem Library.savedEntry
    (checked : x.checked = true)
    (start : x.accepts a img dt mask = true)
    (hit : lib.scan a img dt mask (Opening.limit dt) (x.first dt) select = some (k,stop,depth))
    (fit : Fits a img dt (Opening.limit dt)) :
    select k = true ∧ Agrees dt (Opening.limit dt) (x.first dt) stop ∧
    ∃ n q, At a img dt (Opening.limit dt) k (x.blocks+n) q (mask:=mask) ∧
      Node a img dt mask (Opening.limit dt) k stop depth ∧
      Keeps (x.boundary a dt).model.cells q.model.cells a.stack a.cursor a.out := by
  obtain ⟨pre,pc,ready⟩ := Opening.enter checked start
  obtain ⟨route,selected⟩ := Library.sound hit
  exact ⟨selected,route.walk fit,route.enter fit pre pc ready⟩

theorem Library.entry
    (checked : x.checked = true)
    (start : x.accepts a img dt mask = true)
    (hit : lib.scan a img dt mask (Opening.limit dt) (x.first dt) select = some (k,stop,depth))
    (fit : Fits a img dt (Opening.limit dt)) :
    select k = true ∧ Agrees dt (Opening.limit dt) (x.first dt) stop ∧
    ∃ n q, At a img dt (Opening.limit dt) k (x.blocks+n) q (mask:=mask) ∧
      Node a img dt mask (Opening.limit dt) k stop depth := by
  obtain ⟨selected,walk,n,q,atCall,node,_⟩ := Library.savedEntry checked start hit fit
  exact ⟨selected,walk,n,q,atCall,node⟩

/-- Execute through the actual return to the search caller, including
the selected subtree. Selection may depend on any byte-derived predicate. -/
theorem Library.query [Board] {pa : PAddr} {fw : Nat} {high : Bool}
    (checked : x.checked = true)
    (start : x.accepts a img dt mask = true)
    (hit : lib.scan a img dt mask (Opening.limit dt) (x.first dt) select = some (k,stop,depth))
    (fit : Fits a img dt (Opening.limit dt))
    (i : Runtime.Input machine dt pa fw) (geom : Geometry.Suitable i.config high)
    (ok : i.tailOK img = true) (mapped : pa.toNat + dt.size ≤ 2^39) :
    select k = true ∧ Agrees dt (Opening.limit dt) (x.first dt) stop ∧
    Agrees dt (Opening.limit dt) k stop ∧
    ∃ n q, At a img dt (Opening.limit dt) k (x.blocks+n) q (mask:=mask) ∧
      SkipEnter.Function.Reached i img q.model (x.blocks+n) a.stack a.cursor FindTail.miss
        (Opening.limit dt) stop := by
  obtain ⟨selected,walk,n,q,entry,node⟩ := Library.entry checked start hit fit
  obtain ⟨agree,run⟩ := entry.query fit node i geom ok mapped
  exact ⟨selected,walk,agree,n,q,entry,run⟩

end M0.Runtime.Reloc.Family.Queries.FindNext
