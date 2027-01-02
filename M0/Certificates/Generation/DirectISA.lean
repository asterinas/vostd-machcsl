import M0.Certificates.Generation.SkipFeature
import M0.Certificates.Family.Queries.SkipFeature.Direct.Proof

/-! Follow the actual extension initializer from its checked /cpus
return. Use the structural calls for each selected ISA property without
first constructing a replay trace or predicting CPU visits. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipFeature.Direct
open MachCSL M0.Early M0.Mapped Feature Feature.Mixed

set_option maxHeartbeats 4800000
set_option maxRecDepth 65536

deriving instance Lean.ToExpr for Action
deriving instance Lean.ToExpr for Schedule

def Schedule.direct (p : Schedule) : Nat :=
  p.actions.countP fun | .parse => true | _ => false

def Schedule.cached (p : Schedule) : Nat :=
  p.actions.countP fun | .cached _ => true | _ => false

open private M0.Runtime.Reloc.Family.Queries.SkipFeature.between
  from M0.Certificates.Generation.SkipFeature

/-- Parser, bytes and alignment only guide sharing. The live registers,
stack cells, masked reads and ELF must still pass Scan.applyAt. -/
private def key (src : File) (c : Cut) : Option (Bool × Nat × Array Nat) := do
  let (pos,n) ← Scan.arguments c
  guard (pos+n ≤ src.size)
  return (c.pc == Scan.listEntry,pos % 8,Array.ofFn fun i : Fin n => src.byte (pos + i.val))

/-- Follow the machine's branches until it returns. A new property
is parsed directly. If the same parser sees it again, try one checked
scan at both sites. Reject a failed candidate so the caller can use the original plan. -/
def choose (img : Image) (src : File) (first : Cut) (pool : Array Scan)
    (limit : Option Nat := none) : Option (Schedule × Work) := do
  let fuel := proposalBudget src.size
  let mut actions : Array Action := #[]
  let mut seen : Std.HashMap (Bool × Nat × Array Nat) Nat := {}
  let mut book := #[]
  let mut c := first
  for _ in [:fuel] do
    let (path,entry) ← (M0.Runtime.Reloc.Family.Queries.SkipFeature.between
      img src limit true c true).toOption
    for phase in path do
      let .piece ops _ := phase | none
      actions := actions.push (.batch ops)
    if entry.pc == Feature.stop then
      let some (.lit lo) := Reloc.lookup 0x3cf0 8 entry.cells | none
      let some (.lit hi) := Reloc.lookup 0x3cf8 8 entry.cells | none
      let p : Schedule := ⟨book.toList,actions.toList,⟨lo,hi⟩⟩
      return (p,← p.measure img src fuel first)
    guard (entry.pc == Isa.entry || entry.pc == Scan.listEntry)
    let k ← key src entry
    if let some i := seen[k]? then
      let (nextBook,r) ← (lookupScan img src (probeMask src) entry book pool).toOption
      book := nextBook
      actions := (actions.setIfInBounds i (.cached r.index)).push (.cached r.index)
      c := r.out
    else
      let (_,out) ← scan img src entry fuel
      seen := seen.insert k actions.size
      actions := actions.push .parse
      c := out
  none

end M0.Runtime.Reloc.Family.Queries.SkipFeature.Direct
