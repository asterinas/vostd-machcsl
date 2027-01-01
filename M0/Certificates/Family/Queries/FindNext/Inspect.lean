import M0.Certificates.Family.Queries.FindNext.Read

/-! Return from the selected sibling to the next live discriminator. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipEnter.Function (Tree Agrees)
set_option maxHeartbeats 6400000
set_option maxRecDepth 65536

local instance inspectWindow : Stack.Window := .whole

variable {img : Image} {dt : File} {mask : Mask} {j k mid limit depth stop m fuel : Nat}
  {s : Model} {t : Cut}

variable {high : Nat} {reserve : Bool} {a : SiteInfo} {x : Opening} {lib : Library} {select : Nat → Bool}

section
variable [Stack.Window]

/-- The root search has regained control after a rejected sibling. The
stream points at the next token and the enclosing frame is still live. -/
structure Inspect (a : SiteInfo) (img : Image) (dt : File) (limit j m : Nat) (t : Cut)
    (base : Cut := Reloc.Args.start dt) (mask : Mask := scanMask dt)
    (high : Nat := 0xce70) (reserve : Bool := false) : Prop where
  guarded : Family.advance mask (limited img dt high reserve) base m = some t
  pc : t.pc = FindTail.inspect
  input : FindTail.Input (limited img dt high reserve) t.model a.cursor a.out j (limit-j)
  live : Ready t.model a.stack a.cursor a.out a.key j limit

theorem Inspect.path {base : Cut} (h : Inspect a img dt limit j m t base mask high reserve) :
    Cut.advance (limited img dt high reserve) base m = some t := unmask h.guarded

theorem At.inspect {base : Cut} (atCall : At a img dt limit j m t base mask high reserve) (fit : Fits a img dt limit)
    (node : Node a img dt mask limit j stop depth) (room : stop+8 ≤ limit) :
    ∃ n u, Inspect a img dt limit (stop+4) (m+n) u base mask high reserve ∧
      Keeps t.model.cells u.model.cells a.stack a.cursor a.out ∧
      parentSlice u.model.regs = savedSlice t.model.cells a.stack := by
  obtain ⟨layout,n,q,path,pc,back⟩ := atCall.skip fit node
  have signed := fit.signed
  obtain ⟨u,run,read,_,position,parent,wrote⟩ := atCall.input.pending.toContext.inspectAt
    (mask:=mask) layout back.out back.kept (by omega) (by omega)
  let d := limited img dt high reserve
  change Family.run mask d (jumpPc FindTail.miss) q.model 4 = some (FindTail.inspect,u) at run
  rw [Nat.sub_sub] at read position
  have app : Family.advance mask d q 4 = some (Cut.freeze FindTail.inspect u) := by
    rw [Family.advance,pc,run,Option.map_some]
  refine ⟨n+4,_,⟨by rw [←Nat.add_assoc]; exact maskCombine path app,rfl,?_,?_⟩,?_,?_⟩
  · rw [Cut.thaw]; exact read
  · rw [Cut.thaw]; exact ready parent atCall.input.pending.toSearching position
  · rw [Cut.thaw,wrote]; exact Keeps.reject back.kept
  rw [Cut.thaw]
  exact parentRestored parent

end

theorem Library.inspect
    (checked : x.checked = true)
    (start : x.accepts a img dt mask = true)
    (hit : lib.scan a img dt mask (Opening.limit dt) (x.first dt) select = some (k,stop,depth))
    (fit : Fits a img dt (Opening.limit dt)) (room : stop+8 ≤ Opening.limit dt) :
    ∃ n u, Inspect a img dt (Opening.limit dt) (stop+4) n u (mask:=mask) ∧
      Keeps (x.boundary a dt).model.cells u.model.cells a.stack a.cursor a.out := by
  obtain ⟨_,_,n,q,atCall,node,kept⟩ := Library.savedEntry checked start hit fit
  obtain ⟨r,u,resume,more,_⟩ := atCall.inspect fit node room
  exact ⟨x.blocks+n+r,u,resume,kept.trans more⟩

end M0.Runtime.Reloc.Family.Queries.FindNext
