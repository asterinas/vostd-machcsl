import M0.Certificates.Family.Queries.FindNext.Cpus.ISA.Spec
import M0.Certificates.Generation.FindChosen

/-! Retain both masks from the caller while skipping arbitrary siblings.
The result cut serves as a proposed start for the real ISA continuation. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext.Cpus.ISA
open MachCSL M0.Early Success
set_option maxRecDepth 65536
set_option maxHeartbeats 4800000

deriving instance Lean.ToExpr for Path

def propose (img : Image) (dt : File) (j : Nat) (budget : Nat := 4096) : Except String Path := do
  let call ← proposeCall (data img dt) dt j site Feature.start returned
    (fun p t => callerShelf (site.cursor+288) site p t (some saved) 7 ++
      Feature.initial.cells.map fun c => ⟨Stack.addr c.pos,Pattern.Arg.const c.value⟩) budget
  return ⟨call⟩

def output (span : Success.Span) (result : Pattern.ISA.Snapshot) (dt : File) : Option Cut := do
  let doc ← Fdt.Format.decode dt .opaque
  let .found j := (Fdt.Format.Library.report doc "cpus").outcome | none
  let p ← span.params dt j (Fdt.Format.Library.fieldsAt doc.tokens)
  return result.cut p

end M0.Runtime.Reloc.Family.Queries.FindNext.Cpus.ISA
