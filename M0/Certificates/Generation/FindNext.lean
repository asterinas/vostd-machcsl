import M0.Certificates.Family.Queries.FindNext.Opening
import M0.Certificates.Generation.Observation
import M0.Certificates.Family.Queries.FindNext.Ordinary.Prefix

/-! Generate a proposed find_node comparison for a path component. The
instruction proof and the symbolic output ABI are checked once. Use
Template.matchesAt for each file, including the original sample. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext
open MachCSL M0.Early

local instance : Stack.Window := .whole

deriving instance Lean.ToExpr for Key
deriving instance Lean.ToExpr for Window
deriving instance Lean.ToExpr for Template
deriving instance Lean.ToExpr for Opening

/-- The sample supplies observations only. The proposed template
has independent variables for the cursor and remaining length. -/
def propose [Stack.Window] (img : Image) (dt : File) (sp cur out : PAddr) (key : Key)
    (j limit : Nat) (budget : Nat := 2048) : Except String Template := do
  let w : Window := ⟨sp,cur,out,key,none,8⟩
  let some p := w.parameters dt j limit | throw "invalid cursor offsets"
  let (n,buckets,final) ← Pattern.Observation.collect (Reloc.Args.data img dt)
    p Reloc.Args.writable w.initial budget (fun _ pc => pc == Ordinary.firstPC)
  return ⟨w,n,buckets,final⟩

def project (p : Pattern.Params) (a : Pattern.Arg) (v : Value) : Pattern.Arg :=
  match v with
  | .lit x => (Pattern.Observation.descriptor p a x).getD (Pattern.Arg.const v)
  | _ => Pattern.Arg.const v

/-- Collect the root path once. Parameterize the two cursor words in the
actual entry frame, copying the remaining constants verbatim. A direct
caller stops before root traversal. Diagnostics may request the child. -/
def proposeOpening (img : Image) (dt : File) (a : SiteInfo)
    (room : Nat := 96) (budget : Nat := 2048) (stop : PAddr := FindTail.descend) : Except String Opening := do
  let pos := Fdt.word dt 8
  let w : Window := ⟨a.stack,a.cursor,a.out,a.key,some (pos%8),room⟩
  let some p := Opening.descriptorParams dt pos (pos%8) w.room | throw "invalid root offsets"
  let q := Reloc.Args.start dt
  let cells : Pattern.Facts := q.cells.map fun c =>
    ⟨c.pos,c.width,if c.pos = offset (a.cursor+0) then w.ptr
      else if c.pos = offset (a.cursor+8) then w.left else Pattern.Arg.const c.value⟩
  let input : Pattern.ISA.Snapshot := ⟨q.pc,q.regs.map Pattern.Arg.const,cells⟩
  let (n,buckets,final) ← Pattern.Observation.collect (Reloc.Args.data img dt)
    p Reloc.Args.writable input budget (fun _ pc => pc == stop) (project p)
  let some (.ptr j) := lookup (offset (a.cursor+0)) 8 (final.state.eval p).cells
    | throw "missing root cursor offset"
  return ⟨input,n,buckets,final,pos%8,w.room,j.toNat-pos⟩

/-- Check every word of the suspended caller frame once per call site. -/
macro "check_suspended " window:term : tactic => `(tactic|
  (apply @Template.Suspended.mk $window
   · kernel_rfl
   all_goals first
     | kernel_rfl
     | unfold Template.live SkipReturn.Clear; decide +kernel
     | unfold Template.saved; kernel_rfl
     | unfold Template.word; decide +kernel
     | decide +kernel))

/-- The reusable comparison stops before the first name byte. The
site-specific stack interval and live registers are checked here. -/
macro "check_prologue " window:term : tactic => `(tactic|
  (apply @Ordinary.Prologue.mk $window
   · check_suspended $window
   · apply @Ordinary.Space.mk $window
     · apply @Ordinary.Area.mk $window
       · apply @SkipEnter.Validate.Buffer.mk $window
         all_goals try unfold SkipTail.Writable
         all_goals decide +kernel
       all_goals try unfold SkipTail.Writable
       all_goals decide +kernel
     all_goals try unfold SkipTail.Writable
     all_goals decide +kernel
   all_goals first | kernel_rfl | unfold Template.word; decide +kernel))

end M0.Runtime.Reloc.Family.Queries.FindNext
