import M0.Certificates.Family.Queries.FindNext.Success.Visit

/-! The two matched calls in the argument parser are separated by another complete sibling traversal. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext.Success
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipEnter.Function (Tree Agrees)
set_option maxHeartbeats 6400000
set_option maxRecDepth 65536

local instance activeSpec : Stack.Window := .whole

variable {img : Image} {dt : File} {mask : Mask} {j k mid limit depth stop m fuel : Nat}
  {s : Model} {t : Cut}

open Pattern (Arg Params Fact)
variable {a : SiteInfo} {w : Window} {p : Params} {r : Regs} {u : Model}
  {xs ys : Cells} {v : Value}

structure Stage where
  shelf : Shelf
  blocks : Nat
  buckets : List (List Pattern.Probe)
  final : Pattern.ISA.Snapshot

structure Span where
  alignment : Nat
  room : Nat

section
variable [Stack.Window]

def Span.window (span : Span) (a : SiteInfo) : Window :=
  ⟨a.stack,a.cursor,a.out,a.key,some span.alignment,span.room⟩

def Stage.piece (stage : Stage) (span : Span) (a : SiteInfo) : Piece :=
  ⟨enter (span.window a) stage.shelf,stage.final,stage.buckets,none⟩

def Stage.checked (stage : Stage) (span : Span) (a : SiteInfo) :=
  decide (0 < stage.blocks) && (stage.piece span a).checked Reloc.Args.writable stage.blocks

def Stage.accepts (stage : Stage) (span : Span) (a : SiteInfo) (p : Params)
    (mask : Mask) (img : Image) (dt : File) :=
  (stage.piece span a).accepts p mask (Reloc.Args.data img dt)

def Span.points (span : Span) (a : SiteInfo) (p : Params) (j limit : Nat) : Prop :=
  (span.window a).ptr.eval p = .ptr (SkipTail.addr j) ∧
  (span.window a).left.eval p = .lit (SkipTail.addr (limit-j))

instance (span : Span) (a : SiteInfo) (p : Params) (j limit : Nat) :
    Decidable (span.points a p j limit) := by
  unfold Span.points
  infer_instance

end

/-- One interval starts at the candidate /chosen node and ends immediately
before the first root child of the initrd lookup. The other begins at the
same /chosen node on that lookup and ends at the argument parser's return. -/
structure MatchPath where
  span : Span
  args : Stage
  initrd : Stage

open private M0.Runtime.Reloc.Family.Queries.FindNext.Opening.abi
  from M0.Certificates.Family.Queries.FindNext.Opening

def Stage.ready (stage : Stage) (b : SiteInfo) (p : Params) (first limit : Nat) : Prop :=
  stage.final.pc = FindTail.descend ∧
  M0.Runtime.Reloc.Family.Queries.FindNext.Opening.abi b (stage.final.state.eval p) first limit

instance (stage : Stage) (b : SiteInfo) (p : Params) (first limit : Nat) :
    Decidable (stage.ready b p first limit) := by
  unfold Stage.ready
  infer_instance

/-- The callee-saved s3 word uses the stack-register placeholder in the
sparse model. It denotes the original incoming s3 after substitution. -/
def Stage.returns (stage : Stage) (p : Params) : Prop :=
  let s := stage.final.state.eval p
  stage.final.pc = M0.Args.returnPC ∧
  s.regs.get 2 = .lit Publish.stack ∧ s.regs.get 3 = .reg 3 ∧
  s.regs.get 8 = .lit Copy.infoDst ∧ s.regs.get 9 = .lit Publish.flag ∧
  s.regs.get 18 = .lit (KA.sp-0x180) ∧ s.regs.get 19 = .reg 2 ∧
  s.regs.get 22 = .lit (KA.sp-0x110) ∧
  lookup (0xc000+0x3ef0) 8 s.cells = some (.lit 0)

instance (stage : Stage) (p : Params) : Decidable (stage.returns p) := by
  unfold Stage.returns
  infer_instance

def MatchPath.checked (path : MatchPath) (a b : SiteInfo) :=
  path.args.checked path.span a && path.initrd.checked path.span b

/-- The two stages share the marker's byte position and the remaining
length. Both streams and both caller frames are checked independently. -/
def MatchPath.accepts (path : MatchPath) (a b : SiteInfo) (p : Params)
    (mask : Mask) (img : Image) (dt : File) (x : Opening) (j : Nat) : Bool :=
  let limit := Opening.limit dt
  decide (path.span.points a p j limit ∧ path.span.points b p j limit) &&
    holds path.args.shelf a p (x.boundary a dt).model.cells true &&
    path.args.accepts path.span a p mask img dt &&
    decide (path.args.ready b p (x.first dt) limit) &&
    holds path.initrd.shelf b p (path.args.final.state.eval p).cells false &&
    path.initrd.accepts path.span b p mask img dt &&
    decide (path.initrd.returns p)

end M0.Runtime.Reloc.Family.Queries.FindNext.Success
