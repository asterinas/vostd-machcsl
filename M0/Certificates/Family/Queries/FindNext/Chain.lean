import M0.Certificates.Family.Queries.FindNext.Scope

/-! Structural recursion over sibling calls and their checked, byte-derived subtree contracts. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipEnter.Function (Tree Agrees)
set_option maxHeartbeats 6400000
set_option maxRecDepth 65536

local instance : Stack.Window := .whole

variable {img : Image} {dt : File} {mask : Mask} {j k mid limit depth stop m fuel : Nat}
  {s : Model} {t : Cut}

variable {a : SiteInfo} {origin : Cut} {high : Nat} {reserve : Bool}

section
variable [Stack.Window]

/-- Reached a real call of skip_current_node with the spill slots needed
for its continuation. The block count is an output of the proof. -/
structure At (a : SiteInfo) (img : Image) (dt : File) (limit j m : Nat) (t : Cut)
    (base : Cut := Reloc.Args.start dt) (mask : Mask := scanMask dt)
    (high : Nat := 0xce70) (reserve : Bool := false) : Prop where
  bound : Scope a high reserve
  separated : Separate base.cells
  restricted : Family.advance mask (limited img dt high reserve) base m = some t
  pc : t.pc = KA.skipNode
  input : Called (limited img dt high reserve) t.model a.stack a.cursor a.out a.key j limit

theorem At.skip
    (atCall : At a img dt limit j m t origin mask high reserve) (fit : Fits a img dt limit)
    (node : Node a img dt mask limit j mid depth) :
    SkipReturn.Layout a.stack a.cursor ∧
    ∃ n u, Family.advance mask (limited img dt high reserve) origin (m+n) = some u ∧
      u.pc = jumpPc FindTail.miss ∧
      SkipEnter.Function.Result t.model u.model a.stack a.cursor FindTail.miss limit mid := by
  obtain ⟨_,tree⟩ := node.tree fit
  obtain ⟨cap,storage⟩ := SkipEnter.Properties.capacityBelow (d:=limited img dt high reserve)
    atCall.bound.2.2.1 (fun _ hi => writes.below hi)
    fit.aligned fit.ptr node.room fit.below atCall.bound.2.1
  have desc : SkipProperty.Descriptor (limited img dt high reserve) dt := by
    have h := SkipProperty.argsDescriptor img dt
    cases reserve <;> exact ⟨h.text,h.size,h.beginAt,h.bytes⟩
  refine ⟨cap.layout,?_⟩
  obtain ⟨n,q,body,out⟩ := SkipEnter.Properties.run
    (d:=limited img dt high reserve) (dt:=dt) ⟨rfl,rfl,fit.small⟩ fit.ro desc fit.size fit.signed cap atCall.input.entry
    atCall.input.device tree storage.1 storage.2
  refine ⟨n,Cut.freeze (jumpPc FindTail.miss) q,maskCombine atCall.restricted ?_,rfl,?_⟩
  · rw [Family.advance,atCall.pc,body,Option.map_some]
  rw [Cut.thaw]
  exact out

theorem At.follow {h : Nat}
    (atCall : At a img dt limit j m t origin mask high reserve) (fit : Fits a img dt limit)
    (node : Node a img dt mask limit j mid h)
    (following : Node a img dt mask limit (mid+4) stop depth) :
    ∃ n q, At a img dt limit (mid+4) (m+n) q origin mask high reserve ∧
      Keeps t.model.cells q.model.cells a.stack a.cursor a.out ∧
      savedSlice q.model.cells a.stack = savedSlice t.model.cells a.stack := by
  obtain ⟨layout,n,u,path,pc,back⟩ := atCall.skip fit node
  obtain ⟨tag,room⟩ := following.opening fit
  obtain ⟨k,q,hit,pc,call,kept,saved⟩ := atCall.input.sibling atCall.separated path pc back fit.small fit.size
    layout (by omega) tag (atCall.bound.reject following.mismatch)
  exact ⟨n+5+k,q,⟨atCall.bound,atCall.separated,by rwa [←Nat.add_assoc,←Nat.add_assoc],pc,call⟩,kept,saved⟩

theorem Chain.arrive (route : Chain a img dt mask limit j k stop depth)
    (fit : Fits a img dt limit) (start : At a img dt limit j m t origin mask high reserve) :
    ∃ n q, At a img dt limit k (m+n) q origin mask high reserve ∧ Node a img dt mask limit k stop depth ∧
      Keeps t.model.cells q.model.cells a.stack a.cursor a.out ∧
      savedSlice q.model.cells a.stack = savedSlice t.model.cells a.stack := by
  induction route generalizing m t with
  | last node => exact ⟨0,t,start,node,Keeps.refl,rfl⟩
  | more node tail ih =>
    obtain ⟨_,_,following⟩ := tail.first
    obtain ⟨n,u,path,kept,frame⟩ := start.follow fit node following
    obtain ⟨r,q,endAt,goal,more,final⟩ := ih path
    exact ⟨n+r,q,by rwa [←Nat.add_assoc],goal,kept.trans more,final.trans frame⟩

/-- From the initial BEGIN_NODE branch all the way to the call on the
selected subtree. The number of rejected siblings is unconstrained. -/
theorem Chain.enterFrom (route : Chain a img dt mask limit j k stop depth)
    (fit : Fits a img dt limit)
    (bound : Scope a high reserve) (sep : Separate origin.cells)
    (pre : Family.advance mask (limited img dt high reserve) origin m = some t)
    (pc : t.pc = FindTail.descend)
    (h : Ready t.model a.stack a.cursor a.out a.key j limit) :
    ∃ n q, At a img dt limit k (m+n) q origin mask high reserve ∧ Node a img dt mask limit k stop depth ∧
      Keeps t.model.cells q.model.cells a.stack a.cursor a.out ∧
      savedSlice q.model.cells a.stack = parentSlice t.model.regs := by
  obtain ⟨_,_,node⟩ := route.first
  obtain ⟨n,q,path,tag,call,kept,frame⟩ := h.append sep pre pc (bound.reject node.mismatch)
  obtain ⟨r,u,last,target,more,final⟩ := route.arrive fit ⟨bound,sep,path,tag,call⟩
  exact ⟨n+r,u,by rwa [←Nat.add_assoc],target,kept.trans more,final.trans frame⟩

end

theorem At.path (atCall : At a img dt limit j m t (mask:=mask)) :
    Cut.advance (Reloc.Args.data img dt) (Reloc.Args.start dt) m = some t :=
  Lower.advance (unmask atCall.restricted)

theorem Chain.enter (route : Chain a img dt mask limit j k stop depth)
    (fit : Fits a img dt limit)
    (pre : Family.advance mask (searchData img dt) (Reloc.Args.start dt) m = some t)
    (pc : t.pc = FindTail.descend)
    (h : Ready t.model a.stack a.cursor a.out a.key j limit) :
    ∃ n q, At a img dt limit k (m+n) q (mask:=mask) ∧ Node a img dt mask limit k stop depth ∧
      Keeps t.model.cells q.model.cells a.stack a.cursor a.out := by
  have sep : Separate (Reloc.Args.start dt).cells := by
    change (Reloc.Args.initial dt).cells.Pairwise _
    simp [Reloc.Args.initial,Cell.disjoint]
  obtain ⟨n,q,hit,node,kept,_⟩ := route.enterFrom fit fit.scope sep pre pc h
  exact ⟨n,q,hit,node,kept⟩

theorem At.query [Board] {pa : PAddr} {fw : Nat} {high : Bool}
    (atCall : At a img dt limit j m t (mask:=mask)) (fit : Fits a img dt limit)
    (node : Node a img dt mask limit j stop depth)
    (i : Runtime.Input machine dt pa fw) (geom : Geometry.Suitable i.config high)
    (ok : i.tailOK img = true) (mapped : pa.toNat + dt.size ≤ 2^39) :
    Agrees dt limit j stop ∧
      SkipEnter.Function.Reached i img t.model m a.stack a.cursor FindTail.miss limit stop :=
  atCall.input.fromBytes i geom ok mapped (unmask atCall.restricted) atCall.pc fit.ro fit.small fit.size fit.signed
    node.decoded fit.aligned fit.ptr node.room fit.below fit.fits

end M0.Runtime.Reloc.Family.Queries.FindNext
