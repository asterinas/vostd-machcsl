import M0.Certificates.Family.Queries.FindNext.Opening.Link
import M0.Certificates.Family.Queries.SkipProperty.Args

/-! A direct query checks its static prologue and matched suffix.
The root's padding, properties, and earlier children are covered by
the same structural contract at each independent call site. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext.Success
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open RootFields (Space)
set_option maxHeartbeats 6400000
set_option maxRecDepth 65536

variable [Stack.Window]

/-- The concrete parent slice comes from the first non-NOP after
the root name. Its length is at least the matched child's remaining
length, so both offsets may use the same lower bound. -/
def Span.parent (span : Span) : Pattern.ISA.Snapshot :=
  ⟨FindTail.descend,List.ofFn fun i : Fin 32 =>
    if i = 19 then .ptr ⟨.origin,0⟩
    else if i = 26 then .lit ⟨.originalLen,SkipTail.addr span.room⟩ else .literal 0,[]⟩

def Span.inherits (span : Span) (p : Pattern.Params) (fieldsAt limit : Nat) :=
  parentSlice (span.parent.state.eval p).regs =
    (.ptr (SkipTail.addr fieldsAt),.lit (SkipTail.addr (limit-fieldsAt)))

instance (span : Span) (p : Pattern.Params) (fieldsAt limit : Nat) :
    Decidable (span.inherits p fieldsAt limit) := by unfold Span.inherits; infer_instance

structure Origin (a : SiteInfo) (img : Image) (dt : File) (mask : Mask)
    (limit body fieldsAt j : Nat) : Prop where
  fit : Fits a img dt limit
  pads : RootFields.Padding.Pads dt mask body fieldsAt
  route : ∃ first, RootFields.Fields dt mask limit fieldsAt first ∧
    Prefix a img dt mask limit first j

structure Call where
  opening : Piece
  blocks : Nat
  span : Span
  matched : Stage

def Call.input (s : Call) (a : SiteInfo) :=
  rooted s.span.parent (s.span.window a) s.matched.shelf

def Call.finish (s : Call) (a : SiteInfo) := s.matched.fromSeed (s.input a)

def Call.valid (s : Call) (a : SiteInfo) (writes : Nat → Bool) :=
  s.opening.checked writes s.blocks && RootFields.clear a s.matched.shelf &&
    decide (0 < s.matched.blocks) && (s.finish a).checked writes s.matched.blocks

def Call.observed (s : Call) (a : SiteInfo) (names : Regs) (d : Data) (start : Cut)
    (mask : Mask) (p : Pattern.Params) (body fieldsAt j limit : Nat) : Bool :=
  Pattern.ISA.same start (s.opening.initial.cut p) && s.opening.accepts p mask d &&
    (decide (s.opening.final.pc = RootFields.Padding.enter) &&
      RootFields.Padding.fits (s.opening.final.state.eval p) a body limit) &&
    decide (s.span.points a p j limit ∧ s.span.inherits p fieldsAt limit) &&
    Success.holds s.matched.shelf a p (s.opening.final.state.eval p).cells true names &&
    (s.finish a).accepts p mask d

variable {a : SiteInfo} {img : Image} {dt : File} {mask : Mask} {d : Data} {start t u : Cut}
  {m n first body fieldsAt j limit high : Nat} {reserve : Bool} {names : Regs}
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

private theorem Policy.descriptor (env : Policy a img dt d high reserve) :
    SkipProperty.Descriptor d dt := by
  have known := SkipProperty.argsDescriptor img dt
  have desc : SkipProperty.Descriptor (limited img dt high reserve) dt := by
    cases reserve <;> exact ⟨known.text,known.size,known.beginAt,known.bytes⟩
  rw [←env.same] at desc
  exact ⟨desc.text,desc.size,desc.beginAt,desc.bytes⟩

theorem Call.execute (env : Policy a img dt d high reserve)
    (space : Space d a) (origin : Origin a img dt mask limit body fieldsAt j)
    (sep : Separate start.cells) (global : start.model.regs.get 3 = .reg 3)
    (code : s.valid a d.writable = true)
    (ok : s.observed a names d start mask p body fieldsAt j limit = true) :
    ∃ n u r, Family.advance mask d start n = some u ∧
      u.pc = s.matched.final.pc ∧ (bind r names).get 3 = .reg 3 ∧
      Extends (Substitution.model (bind r names) (s.matched.final.state.eval p)) u.model := by
  simp only [Call.valid,Bool.and_eq_true,decide_eq_true_eq] at code
  obtain ⟨⟨⟨opening,clear⟩,positive⟩,matchCode⟩ := code
  simp only [Call.observed,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨initial,obs⟩,⟨pc,live⟩⟩,⟨points,inheritance⟩⟩,held⟩,reads⟩ := ok
  have pre : Family.advance mask d start s.blocks = some (s.opening.final.cut p) := by
    rw [Pattern.ISA.same_eq initial]
    exact Piece.correct (s:=s.opening) (d:=d) opening obs
  have thaw : (s.opening.final.cut p).model = s.opening.final.state.eval p := Cut.thaw _ _
  rw [←thaw] at live held
  obtain ⟨_,_,entry⟩ := RootFields.Padding.entry live
  obtain ⟨fit,pads,_,fields,before⟩ := origin
  have text := congrArg Data.text env.same
  have size := congrArg Data.size env.same
  have source : SkipTail.Source d dt := ⟨text,size,fit.small⟩
  have ro : SkipReturn.MaskLiteral d := by
    unfold SkipReturn.MaskLiteral
    have same := congrArg Data.ro env.same
    rw [show d.ro = (searchData img dt).ro from same]
    exact fit.ro
  obtain ⟨_,v,walk,atFirst,child,base,safe⟩ :=
    fields.walk pads source ro env.descriptor space fit.signed pre pc entry
  obtain ⟨_,t,hit,resume,ready,kept,parent⟩ := before.resume env sep walk atFirst child
  obtain ⟨u,tail,final,ext⟩ := Stage.runAt (d:=d) (stage:=s.matched)
    env.fixed (s.input a) rfl (rooted_eq _ _ names (parent.trans (base.trans inheritance.symm)))
    positive matchCode resume ready (sep.advance hit) points
    ((safe.available clear (Available.first held)).keep kept) reads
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
