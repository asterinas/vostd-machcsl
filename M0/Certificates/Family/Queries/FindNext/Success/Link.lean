import M0.Certificates.Family.Queries.FindNext.Success.Proof

/-! The two matched argument calls share the same structural sibling traversal. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext.Success
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipEnter.Function (Tree Agrees)
set_option maxHeartbeats 6400000
set_option maxRecDepth 65536

local instance activeLink : Stack.Window := .whole

variable {img : Image} {dt : File} {mask : Mask} {j k mid limit depth stop m fuel : Nat}
  {s : Model} {t : Cut}

open Pattern (Params)
variable {a : SiteInfo} {first : Nat}

/-- A caller can be at the target child already, or it has to skip a
nonempty chain of earlier children and inspect its successor. The
matched stage checks the target in either case. -/
inductive Prefix [Stack.Window] (a : SiteInfo) (img : Image) (dt : File) (mask : Mask)
    (limit first : Nat) : Nat → Prop where
  | here : Prefix a img dt mask limit first first
  | skipped {k stop depth : Nat} (route : Chain a img dt mask limit first k stop depth)
      (fit : Fits a img dt limit)
      (tag : SkipTail.Word dt mask (stop+4) 1) (room : stop+8 ≤ limit) :
      Prefix a img dt mask limit first (stop+4)

theorem Prefix.follow
    (before : Prefix a img dt mask limit first j)
    (pre : Entry a img dt mask limit first m t) :
    ∃ n q, Entry a img dt mask limit j n q ∧
      Keeps t.model.cells q.model.cells a.stack a.cursor a.out := by
  cases before with
  | here => exact ⟨m,t,pre,Keeps.refl⟩
  | skipped route fit tag room => exact pre.through route fit tag room

end M0.Runtime.Reloc.Family.Queries.FindNext.Success
