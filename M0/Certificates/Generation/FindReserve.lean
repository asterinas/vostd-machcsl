import M0.Certificates.Generation.FindChosen
import M0.Certificates.Family.Queries.FindNext.Reservations.Spec

/-! Generate the finite pieces only. Neither sibling traversal nor the
root END_NODE scan appears in the proposed execution traces. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext.Reservations
open MachCSL M0.Early
open Pattern (Arg)
open Success (Stage Shelf)

local instance proposedReserve : Stack.Window := .whole

deriving instance Lean.ToExpr for Path

open private M0.Runtime.Reloc.Family.Queries.FindNext.Success.placeholder
  from M0.Certificates.Generation.FindChosen

private def suspended (a : SiteInfo) (p : Pattern.Params) (q : Pattern.ISA.Snapshot)
    (rename : Bool) : Shelf :=
  q.cells.filterMap fun c =>
    let addr := Stack.addr c.pos
    let v := match rename,c.value with
      | true,.reg i =>
        Arg.const (M0.Runtime.Reloc.Family.Queries.FindNext.Success.placeholder (subst Regs.init) (.reg i))
      | _,arg => arg
    if c.width = 8 ∧ stable (v.eval p) ∧ Safe a.stack a.cursor a.out addr ∧
        RootFields.clear a [⟨addr,v⟩] then
      some ⟨addr,v⟩
    else none

def propose (img : Image) (dt : File) (budget : Nat := 4096) : Except String Path := do
  let d := Discover.data img dt
  let room := min 512 (dt.size-Fdt.word dt 16)
  let some p := parameters dt room | throw "invalid reservation-map offsets"
  let q := Reserve.start dt
  let entry : Pattern.ISA.Snapshot := ⟨q.pc,q.regs.map Arg.const,
    [⟨0x9de8,8,.ptr ⟨.body,0⟩⟩,⟨0x9df0,8,.lit ⟨.remaining,SkipTail.addr room⟩⟩]⟩
  let (n,book,t) ← Pattern.Observation.collect d p d.writable entry budget
    (fun _ pc => pc == RootFields.Padding.enter) (project p)
  let some (.ptr j) := lookup (offset (direct.cursor+0)) 8 (t.state.eval p).cells
    | throw "missing reservation search cursor"
  let x : Opening := ⟨entry,n,book,t,0,room,j.toNat-Fdt.word dt 8⟩
  let first := suspended direct p t true
  let (k,reads,u) ← Pattern.Observation.collect d p d.writable (resume direct first)
    budget (fun _ pc => pc == RootFields.Padding.enter) (project p)
  let second := suspended aliases p u false
  let (m,last,v) ← Pattern.Observation.collect d p d.writable (resume aliases second)
    budget (fun _ pc => pc == Geometry.CollectStart.pc) (project p)
  return ⟨x,⟨first,k,reads,u⟩,⟨second,m,last,v⟩⟩

end M0.Runtime.Reloc.Family.Queries.FindNext.Reservations
