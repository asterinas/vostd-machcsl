import M0.Certificates.Family.Queries.FindNext.Success.Proof

/-! Complete the argument parser from two structural sibling traversals and the matched-call contracts. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext.Success
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipEnter.Function (Tree Agrees)
set_option maxHeartbeats 6400000
set_option maxRecDepth 65536

local instance activeLink : Stack.Window := .whole

variable {img : Image} {dt : File} {mask : Mask} {j k mid limit depth stop m fuel : Nat}
  {s : Model} {t : Cut}

open Pattern (Params)
variable {a b : SiteInfo} {p : Params} {path : MatchPath} {x : Opening}
  {first : Nat}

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

/-- Both lookups reach the same candidate, which may be the first child.
They need not spend the same number of blocks. The result includes
the original zero discriminant in the initrd slot. -/
theorem MatchPath.trace
    (root : x.checked = true)
    (start : x.accepts a img dt mask = true)
    (args : Prefix a img dt mask (Opening.limit dt) (x.first dt) j)
    (initrd : Prefix b img dt mask (Opening.limit dt) (x.first dt) j)
    (code : path.checked a b = true)
    (accept : path.accepts a b p mask img dt x j = true) :
    ∃ n, Family.Trace mask (Reloc.Args.data img dt) Reloc.Args.Final (Reloc.Args.start dt) n := by
  obtain ⟨firstCode,secondCode⟩ := Bool.and_eq_true_iff.mp code
  simp only [MatchPath.accepts,Bool.and_eq_true,decide_eq_true_eq] at accept
  obtain ⟨⟨⟨⟨⟨⟨⟨ptr,ptr'⟩,stored⟩,observe⟩,resume⟩,stored'⟩,observe'⟩,exit⟩ := accept
  obtain ⟨n,t,entry,remains⟩ := args.follow (Entry.first root start)
  obtain ⟨u,pre,pc,ext⟩ := Stage.transfer firstCode entry ptr
    ((Available.first stored).keep remains) observe
  have again : Entry b img dt mask (Opening.limit dt) (x.first dt) (n+path.args.blocks) u :=
    ⟨pre,pc.trans resume.1,path.args.resume resume ext⟩
  obtain ⟨m,v,chosen,kept⟩ := initrd.follow again
  exact ⟨_,Stage.verify secondCode chosen ptr' ((Available.later stored' ext).keep kept) observe' exit⟩

end M0.Runtime.Reloc.Family.Queries.FindNext.Success
