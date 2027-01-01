import M0.Certificates.Family.Queries.FindNext.Success.Link

/-! A single direct-component search in its caller's own stack window.
The two finite pieces cover opening the root and reading the match.
All skipped children are discharged by the structural prefix proof. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext.Success
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
set_option maxHeartbeats 5200000
set_option maxRecDepth 65536

variable [Stack.Window]

structure Call where
  opening : Opening
  span : Span
  matched : Stage

def Call.input (s : Call) (a : SiteInfo) :=
  rooted s.opening.final (s.span.window a) s.matched.shelf

def Call.finish (s : Call) (a : SiteInfo) := s.matched.fromSeed (s.input a)

def Call.valid (s : Call) (a : SiteInfo) (writes : Nat → Bool) :=
  s.opening.piece.checked writes s.opening.blocks && decide (0 < s.matched.blocks) && (s.finish a).checked writes s.matched.blocks

open private M0.Runtime.Reloc.Family.Queries.FindNext.Opening.abi
  M0.Runtime.Reloc.Family.Queries.FindNext.Opening.ready
  from M0.Certificates.Family.Queries.FindNext.Opening

def Call.observed (s : Call) (a : SiteInfo) (names : Regs) (d : Data) (start : Cut)
    (mask : Mask) (p : Pattern.Params) (first j limit : Nat) : Bool :=
  Pattern.ISA.same start (s.opening.start.cut p) && s.opening.piece.accepts p mask d &&
    decide (s.opening.final.pc = FindTail.descend ∧
      M0.Runtime.Reloc.Family.Queries.FindNext.Opening.abi a (s.opening.final.state.eval p) first limit) &&
    decide (s.span.points a p j limit) &&
    holds s.matched.shelf a p (s.opening.final.state.eval p).cells true names &&
    (s.finish a).accepts p mask d

variable {a : SiteInfo} {img : Image} {dt : File} {mask : Mask} {d : Data} {start t u : Cut}
  {m n first j limit high : Nat} {reserve : Bool} {names : Regs}
  {s : Call} {p : Pattern.Params}

/-- The effective policy during recursion may be narrower than the
caller policy. The descriptor and the immutable bytes must agree. -/
structure Policy (a : SiteInfo) (img : Image) (dt : File) (d : Data)
    (high : Nat) (reserve : Bool) : Prop where
  bounds : Scope a high reserve
  same : {d with writable := writes high reserve} = limited img dt high reserve
  allows : Frame.Allows d (writes high reserve)
  fixed : Independent d

theorem Policy.widen (env : Policy a img dt d high reserve)
    (path : Family.advance mask (limited img dt high reserve) t n = some u) :
    Family.advance mask d t n = some u := by
  rw [←env.same] at path
  obtain ⟨⟨_,_⟩,hit,rfl⟩ := Option.map_eq_some_iff.mp path
  have run := Frame.extend (ys:=[]) env.allows (by rfl) hit
  simp only [List.append_nil,List.filter_nil] at run
  rw [Family.advance,run,Option.map_some]

theorem Prefix.resume (env : Policy a img dt d high reserve)
    (before : Prefix a img dt mask limit first j) (sep : Separate start.cells)
    (pre : Family.advance mask d start m = some t)
    (pc : t.pc = FindTail.descend)
    (live : Ready t.model a.stack a.cursor a.out a.key first limit) :
    ∃ n u, Family.advance mask d start n = some u ∧
      u.pc = FindTail.descend ∧ Ready u.model a.stack a.cursor a.out a.key j limit ∧
      Keeps t.model.cells u.model.cells a.stack a.cursor a.out ∧
      parentSlice u.model.regs = parentSlice t.model.regs := by
  cases before with
  | here => exact ⟨m,t,pre,pc,live,Keeps.refl,rfl⟩
  | skipped route fit tag room =>
    obtain ⟨_,u,hit,resume,ready,kept,parent⟩ :=
      throughAt env.bounds (sep.advance pre) pc live route fit tag room
    exact ⟨_,u,maskCombine pre (env.widen hit),resume,ready,kept,parent⟩

theorem Call.execute (env : Policy a img dt d high reserve)
    (before : Prefix a img dt mask limit first j)
    (sep : Separate start.cells) (global : start.model.regs.get 3 = .reg 3)
    (code : s.valid a d.writable = true)
    (ok : s.observed a names d start mask p first j limit = true) :
    ∃ n u r, Family.advance mask d start n = some u ∧
      u.pc = s.matched.final.pc ∧ (bind r names).get 3 = .reg 3 ∧
      Extends (Substitution.model (bind r names) (s.matched.final.state.eval p)) u.model := by
  obtain ⟨opening,matchCode⟩ := Bool.and_eq_true_iff.mp code
  obtain ⟨opening,positive⟩ := Bool.and_eq_true_iff.mp opening
  simp only [Call.observed,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨initial,obs⟩,⟨pc,live⟩⟩,points⟩,held⟩,reads⟩ := ok
  have pre : Family.advance mask d start s.opening.blocks = some (s.opening.final.cut p) := by
    rw [Pattern.ISA.same_eq initial]
    exact Piece.correct (s:=s.opening.piece) (d:=d) opening obs
  have entry := M0.Runtime.Reloc.Family.Queries.FindNext.Opening.ready live
  have thaw : (s.opening.final.cut p).model = s.opening.final.state.eval p := Cut.thaw _ _
  rw [←thaw] at entry held
  obtain ⟨_,t,hit,resume,ready,kept,parent⟩ := before.resume env sep pre pc entry
  rw [thaw] at parent
  obtain ⟨u,tail,final,ext⟩ := Stage.runAt (d:=d) (stage:=s.matched)
    env.fixed (s.input a) rfl (rooted_eq _ _ names parent)
    (of_decide_eq_true positive) matchCode resume ready (sep.advance hit) points
    ((Available.first held).keep kept) reads
  exact ⟨_,u,t.model.regs,maskCombine hit tail,final,
    (Registers.preservesGP (unmask hit)).trans global,ext⟩

open private M0.Runtime.Reloc.Family.Substitution.lookup from M0.Certificates.Family.Substitution

omit [Stack.Window] in
theorem transferredWord {r : Regs} {t u : Model} {i n : Nat} {v : Value} (positive : 0 < n)
    (ext : Extends (Substitution.model r t) u)
    (found : lookup i n t.cells = some v) :
    lookup i n u.cells = some (Substitution.value r v) := by
  have cell := M0.Runtime.Reloc.Family.Substitution.lookup r found
  exact ext.sep.lookupOf positive (ext.sub (member cell))

end M0.Runtime.Reloc.Family.Queries.FindNext.Success
