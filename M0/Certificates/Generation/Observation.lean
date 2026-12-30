import M0.Certificates.Family.Queries.Piece
import Lean

/-! Untrusted discovery of relocatable reads for the linked parser.
Only proposals use this routine. A consumer must check the code, entry
state, observations and return contract against the requested file. -/
namespace M0.Runtime.Reloc.Pattern
open MachCSL M0.Early

deriving instance Lean.ToExpr for Load
deriving instance Lean.ToExpr for RootField
deriving instance Lean.ToExpr for Axis
deriving instance Lean.ToExpr for Pattern.Word
deriving instance Lean.ToExpr for Arg
deriving instance Lean.ToExpr for Pattern.Probe
deriving instance Lean.ToExpr for Fact
deriving instance Lean.ToExpr for ISA.Snapshot

namespace Observation
variable [Stack.Window]

/-- Relocate descriptor values observed by any parser entry. Variable
address axes are selected by the load location, never by value alone. -/
def descriptor (p : Params) (a : Arg) (v : PAddr) : Option Arg := do
  let axis ←
    if a = Arg.literal (KA.deviceTree+8) then some Axis.fileSize
    else if a = Arg.literal (KA.deviceTree+24) then some .structOffset
    else if a = Arg.literal (KA.deviceTree+28) then some .names
    else if a = Arg.literal (KA.deviceTree+48) then some .stringBytes
    else if a = Arg.literal (KA.deviceTree+52) then some .extent
    else none
  return .lit ⟨axis,v-Ascii.idx (p.delta axis)⟩

private def observe (d : Data) (p : Params) (project : Arg → Value → Arg)
    (s : Pattern.State) (book : Footprint) (i : Site) : Option Footprint := do
  let .load op _ rs k := i.act | return book
  let a ← (s.regs.get rs).add (.literal (k.signExtend 64))
  if (Pattern.fetch book s.cells op a).isSome then return book
  let x ← Reloc.fetch d [] op (a.eval p)
  let j := book.index a
  let bucket ← book.buckets[j]?
  return ⟨book.index,book.buckets.set j (⟨a,op,project a x⟩ :: bucket)⟩

/-- A caller may propose symbolic descriptor words and relocatable
payload values. Missing reads make the ordinary checker take over. -/
def collect (d : Data) (p : Params) (write : Nat → Bool) (seed : ISA.Snapshot)
    (budget : Nat) (stop : Nat → PAddr → Bool)
    (project : Arg → Value → Arg := fun _ => Arg.const) :
    Except String (Nat × List (List Probe) × ISA.Snapshot) := do
  let mut book : Footprint := ⟨ISA.index,List.replicate 64 []⟩
  let mut pc := seed.pc
  let mut s := seed.state
  for n in [:budget] do
    if stop n pc then
      let regs := List.ofFn fun i : Fin 32 => s.regs (BitVec.ofFin i)
      return (n,book.buckets,⟨pc,regs,s.cells⟩)
    let some b := program.lookup pc | throw s!"unknown parser block at {pc}"
    let some xs := b.sites | throw s!"unsupported parser block at {pc}"
    for i in xs do
      let some fresh := observe d p project s book i | throw s!"missing parser read at {pc}"
      let some (q,t) := Pattern.act fresh write i.pc (i.row.npc i.pc) s i.act
        | throw s!"unsupported parser operation at {pc}"
      book := fresh
      pc := q
      s := t
  throw "parser search exhausted"

end Observation
end M0.Runtime.Reloc.Pattern
