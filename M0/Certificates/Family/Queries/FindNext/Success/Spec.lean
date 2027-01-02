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
before scanning root fields during the initrd lookup. The other begins at the
same /chosen node on that lookup and ends at the argument parser's return. -/
structure MatchPath where
  span : Span
  args : Stage
  initrd : Stage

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

end M0.Runtime.Reloc.Family.Queries.FindNext.Success
