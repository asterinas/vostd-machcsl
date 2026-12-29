import M0.Certificates.Generation.Proposals
import M0.Certificates.Family.Mixed.ISA.Spec

/-! Untrusted generation of a relocatable extension scan. Whenever the
symbolic run needs a new external byte, record the address, load width
and result from this file. A checked proof later uses only this finite
set of observations. -/
namespace M0.Runtime.Reloc.Feature.Mixed
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped Family Family.Queries
open Pattern Pattern.ISA

set_option maxHeartbeats 4800000
set_option maxRecDepth 32768

deriving instance Lean.ToExpr for Load
deriving instance Lean.ToExpr for RootField
deriving instance Lean.ToExpr for Axis
deriving instance Lean.ToExpr for Pattern.Word
deriving instance Lean.ToExpr for Arg
deriving instance Lean.ToExpr for Pattern.Probe
deriving instance Lean.ToExpr for Fact
deriving instance Lean.ToExpr for Snapshot
deriving instance Lean.ToExpr for Scan

namespace Scan

private def observe (d : Data) (p : Params) (s : Pattern.State) (book : Footprint)
    (i : Site) : Option Footprint := do
  let .load op _ rs k := i.act | return book
  let a ← (s.regs.get rs).add (.literal (k.signExtend 64))
  if (Pattern.fetch book s.cells op a).isSome then return book
  let x ← Reloc.fetch d [] op (a.eval p)
  let j := book.index a
  let bucket ← book.buckets[j]?
  return ⟨book.index,book.buckets.set j (⟨a,op,Arg.const x⟩ :: bucket)⟩

def generate (img : Image) (src : File) (c : Cut) : Except String Scan := do
  let some (pos,size) := arguments c | throw "missing ISA slice"
  let some p := params src pos | throw "unaligned ISA base"
  let bias := pos % 8
  let mut book : Footprint := ⟨ISA.index,List.replicate 64 []⟩
  let list := c.pc == listEntry
  let start := seed size bias list
  let mut pc := start.pc
  let mut s := start.state
  let d := framed img src
  for n in [:proposalBudget src.size] do
    if pc == listExit || pc == Isa.exitPC then
      let regs := List.ofFn fun i : Fin 32 => s.regs (BitVec.ofFin i)
      return ⟨list,size,bias,n,book.buckets,⟨pc,regs,s.cells⟩⟩
    let some b := program.lookup pc | throw s!"unknown ISA block at {pc}"
    let some xs := b.sites | throw s!"unsupported ISA block at {pc}"
    for i in xs do
      let some fresh := observe d p s book i | throw s!"missing ISA read at {pc}"
      let some (q,t) := Pattern.act fresh (writable list) i.pc (i.row.npc i.pc) s i.act
        | throw s!"unsupported ISA operation at {pc}"
      book := fresh
      pc := q
      s := t
  throw "ISA search exhausted"

end Scan
end M0.Runtime.Reloc.Feature.Mixed
