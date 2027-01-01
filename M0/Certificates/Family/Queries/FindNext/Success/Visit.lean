import M0.Certificates.Family.Queries.FindNext.Success.Frame

/-! The first argument lookup and the nested initrd lookup share this sibling traversal. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext.Success
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipEnter.Function (Tree Agrees)
set_option maxHeartbeats 6400000
set_option maxRecDepth 65536

local instance activeVisit : Stack.Window := .whole

variable {img : Image} {dt : File} {mask : Mask} {j k mid limit depth stop m fuel : Nat}
  {s : Model} {t : Cut}

variable {a : SiteInfo} {x : Opening} {lib : Library} {select : Nat → Bool}

/-- Execution at the recursive child call. Its incoming path may already
contain writes in the caller's own frame, for example bootargs. -/
structure Entry (a : SiteInfo) (img : Image) (dt : File) (mask : Mask) (limit j m : Nat) (t : Cut) : Prop where
  path : Family.advance mask (Reloc.Args.data img dt) (Reloc.Args.start dt) m = some t
  pc : t.pc = FindTail.descend
  args : Ready t.model a.stack a.cursor a.out a.key j limit

theorem Entry.first (checked : x.checked = true) (start : x.accepts a img dt mask = true) :
    Entry a img dt mask (Opening.limit dt) (x.first dt) x.blocks (x.boundary a dt) := by
  obtain ⟨path,pc,args⟩ := Opening.enter checked start
  exact ⟨Lower.masked path,pc,args⟩

section
variable [Stack.Window] {reserve : Bool}

private theorem immediate {base : Cut} {n high : Nat}
    (h : Inspect a img dt limit j n t base mask high reserve) (fit : Fits a img dt limit)
    (tag : SkipTail.Word dt mask j 1) :
    ∃ q, Family.advance mask (limited img dt high reserve) base (n+1) = some q ∧
      q.pc = FindTail.descend ∧ Ready q.model a.stack a.cursor a.out a.key j limit ∧
      t.model.cells = q.model.cells ∧ parentSlice q.model.regs = parentSlice t.model.regs := by
  let d := limited img dt high reserve
  obtain ⟨v,step,equal,stable⟩ :=
    FindTail.immediate (dt:=dt) ⟨rfl,rfl,fit.small⟩ h.input tag
  have path : Family.advance mask d t 1 = some (Cut.freeze FindTail.descend v) := by
    have run : Family.run mask d FindTail.inspect t.model 1 = some (FindTail.descend,v) := by
      rw [Family.run,step,Option.bind_some,Family.run]
    rw [Family.advance,h.pc,run,Option.map_some]
  refine ⟨_,maskCombine h.guarded path,rfl,?_,?_,?_⟩
  · rw [Cut.thaw]
    exact ⟨(stable 2 (by decide)).trans h.live.stack,(stable 8 (by decide)).trans h.live.result,
      (stable 9 (by decide)).trans h.live.cursor,(stable 18 (by decide)).trans h.live.device,
      (stable 20 (by decide)).trans h.live.count,(stable 21 (by decide)).trans h.live.child,
      (stable 22 (by decide)).trans h.live.path,(stable 24 (by decide)).trans h.live.width,
      by rw [equal];exact h.live.pos⟩
  · rw [Cut.thaw,equal]
  rw [Cut.thaw]
  exact Prod.ext (stable 19 (by decide)) (stable 26 (by decide))

/-- Execute a nonempty prefix within a caller-specific write limit.
All three searches use the identical recursive code proof. -/
theorem throughAt {high : Nat}
    (bound : Scope a high reserve) (sep : Separate t.cells) (pc : t.pc = FindTail.descend)
    (args : Ready t.model a.stack a.cursor a.out a.key j limit)
    (route : Chain a img dt mask limit j k stop depth)
    (fit : Fits a img dt limit)
    (tag : SkipTail.Word dt mask (stop+4) 1) (room : stop+8 ≤ limit) :
    ∃ n q, Family.advance mask (limited img dt high reserve) t n = some q ∧
      q.pc = FindTail.descend ∧ Ready q.model a.stack a.cursor a.out a.key (stop+4) limit ∧
      Keeps t.model.cells q.model.cells a.stack a.cursor a.out ∧
      parentSlice q.model.regs = parentSlice t.model.regs := by
  let fst := Cut.freeze t.pc t.model
  have live : Ready fst.model a.stack a.cursor a.out a.key j limit := by
    simp only [fst,Cut.thaw]; exact args
  have init : Family.advance mask (limited img dt high reserve) t 0 = some fst := rfl
  obtain ⟨_,_,call,node,kept,frame⟩ := route.enterFrom fit bound sep init pc live
  obtain ⟨_,_,test,more,recovered⟩ := call.inspect fit node room
  obtain ⟨u,last,back,ready,same,stable⟩ := immediate test fit tag
  simp only [fst,Cut.thaw] at kept frame
  refine ⟨_,u,last,back,ready,?_,stable.trans (recovered.trans frame)⟩
  rw [←same]
  exact kept.trans more

end

theorem Entry.through
    (pre : Entry a img dt mask limit j m t)
    (route : Chain a img dt mask limit j k stop depth)
    (fit : Fits a img dt limit)
    (tag : SkipTail.Word dt mask (stop+4) 1) (room : stop+8 ≤ limit) :
    ∃ n q, Entry a img dt mask limit (stop+4) n q ∧
      Keeps t.model.cells q.model.cells a.stack a.cursor a.out := by
  obtain ⟨n,q,hit,pc,ready,kept,_⟩ := throughAt fit.scope (Separate.arguments pre.path)
    pre.pc pre.args route fit tag room
  exact ⟨_,q,⟨maskCombine pre.path (Lower.masked hit),pc,ready⟩,kept⟩

end M0.Runtime.Reloc.Family.Queries.FindNext.Success
