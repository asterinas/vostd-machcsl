import M0.Certificates.Generation.FindNext
import M0.Certificates.Family.Queries.FindNext.Success.Sites
import M0.Certificates.Family.Queries.FindNext.Success.Call

/-! Propose reusable matched calls for the linked argument reader.
Only the two matching paths are collected. Both sibling traversals are
checked independently against the structure of the candidate file. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext.Success
open MachCSL M0.Early
open Pattern (Arg Params Fact)
open SkipReturn.Search (slot value)

local instance generateWindow : Stack.Window := .whole

deriving instance Lean.ToExpr for Span
deriving instance Lean.ToExpr for Word
deriving instance Lean.ToExpr for Stage
deriving instance Lean.ToExpr for MatchPath
deriving instance Lean.ToExpr for Call

def Span.params (span : Span) (dt : File) (j : Nat) : Option Params :=
  Opening.descriptorParams dt j span.alignment span.room

def MatchPath.params (path : MatchPath) := path.span.params

private def placeholder (names : Regs) : Value → Value
  | .reg i =>
    .reg ((placeholders.find? fun r => decide (names.get r = .reg i)).getD i)
  | x => x

private def firstShelf (a : SiteInfo) (c : Cut) : Shelf :=
  (List.ofFn fun i : Fin 13 =>
    Word.mk (slot (a.stack+336) i) (Arg.const (placeholder labels (value c.cells (a.stack+336) i)))) ++
    [⟨a.cursor+16,.literal KA.earlyInfo⟩,⟨a.cursor+24,.literal Chosen.returnPC⟩]

/-- Keep the find_node spill slots and the words restored by the
initramfs and arguments epilogues. This pruning is proposal-only. -/
def callerShelf [Stack.Window] (outer : PAddr) (b : SiteInfo) (p : Params) (q : Pattern.ISA.Snapshot)
    (rename : Option Regs := none) (outerWords : Nat := 3) : Shelf :=
  q.cells.filterMap fun c =>
    let a := Stack.addr c.pos
    let live :=
      (offset (slot (b.stack+336) 12) ≤ c.pos && c.pos ≤ offset (slot (b.stack+336) 0)) ||
      (offset (b.cursor+136) ≤ c.pos && c.pos ≤ offset (b.cursor+184)) ||
      (offset (outer+8) ≤ c.pos && c.pos ≤ offset (outer+SkipTail.addr (8*outerWords)))
    let value := match rename,c.value with
      | some names,.reg i => Arg.const (placeholder names (.reg i))
      | _,arg => arg
    if live ∧ c.width = 8 ∧ fixed (value.eval p) ∧ Safe b.stack b.cursor b.out a then
      some ⟨a,value⟩
    else none

/-- Collect the opening and matched suffix, omitting the entire walk
between them. The caller selects the live words at the first child. -/
def proposeCall [Stack.Window] (d : Data) (dt : File) (j : Nat) (site : SiteInfo)
    (start : Cut) (stop : PAddr) (saved : Params → Pattern.ISA.Snapshot → Shelf)
    (budget : Nat := 4096) : Except String Call := do
  let span : Span := ⟨j%8,min 512 (Opening.limit dt-j)⟩
  let some p := span.params dt j | throw "invalid component offsets"
  let entry : Pattern.ISA.Snapshot := ⟨start.pc,start.regs.map Arg.const,
    start.cells.map fun c => ⟨c.pos,c.width,Arg.const c.value⟩⟩
  let (n,book,t) ← Pattern.Observation.collect d p d.writable entry budget
    (fun _ pc => pc == FindTail.descend) (project p)
  let some (.ptr first) := lookup (offset (site.cursor+0)) 8 (t.state.eval p).cells
    | throw "missing first sibling cursor"
  let pos := Fdt.word dt 8
  let root : Opening := ⟨entry,n,book,t,pos%8,min 512 (Fdt.word dt 36),first.toNat-pos⟩
  let shelf := saved p t
  let (k,reads,u) ← Pattern.Observation.collect d p d.writable (rooted t (span.window site) shelf)
    budget (fun _ pc => pc == stop) (project p)
  return ⟨root,span,⟨shelf,k,reads,u⟩⟩

def proposeMatch (img : Image) (dt : File) (a b : SiteInfo) (x : Opening) (j : Nat)
    (budget : Nat := 4096) : Except String MatchPath := do
  let d := Reloc.Args.data img dt
  let span : Span := ⟨j%8,min 512 (Opening.limit dt-j)⟩
  let some p := span.params dt j | throw "invalid matched node offsets"
  let first := firstShelf a (x.boundary a dt)
  let (n,book,mid) ← Pattern.Observation.collect d p d.writable
    (enter (span.window a) first) budget (fun i pc => i>1 && pc == FindTail.descend) (project p)
  let second := callerShelf a.cursor b p mid
  let (k,rest,last) ← Pattern.Observation.collect d p d.writable
    (enter (span.window b) second) budget (fun _ pc => pc == M0.Args.returnPC) (project p)
  return ⟨span,⟨first,n,book,mid⟩,⟨second,k,rest,last⟩⟩

end M0.Runtime.Reloc.Family.Queries.FindNext.Success
