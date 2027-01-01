import Verification.M0.Regression.SkipCpusEntry

/-! The search begins at the argument reader's real entry. Comparison
templates are shared even when a new child moves the CPU subtree.
Every property, descendant and sibling is decoded from the input. -/
namespace M0.SkipCpusCheck
open Lean MachCSL M0.Runtime M0.Runtime.Reloc Family Family.Queries
open M0.RelocatedSuffix (long)
open M0.SkipCpusEntry
open M0.Artifact (image)
open M0.SkipComparison

def data := Reloc.Args.data image long

local instance : Stack.Window := .whole
set_option maxHeartbeats 64000000
set_option maxRecDepth 65536

theorem returned [Board] {pa : PAddr} {fw : Nat} {high : Bool}
    (i : Input machine long pa fw) (geom : Geometry.Suitable i.config high)
    (ok : i.tailOK image = true) (mapped : pa.toNat + long.size ≤ 2^39) :
    SkipEnter.Function.Agrees long 1228 116 1020 ∧
    SkipEnter.Function.Agrees long 1228 268 1020 ∧
    ∃ k sample n q e st, Cut.advance data (Reloc.Args.start long) (opening.blocks+k) = some sample ∧
      sample.pc = KA.skipNode ∧
      Cut.advance data (Reloc.Args.start long) (opening.blocks+k+n) = some q ∧
      SkipEnter.Function.Result sample.model q.model sp cur FindTail.miss 1228 1020 ∧
      program.run i.config.ram KA.nodeFind (i.commonStart image) (opening.blocks+k+n) =
        some (jumpPc FindTail.miss,q.model.atFrame e st (Reloc.Args.memory i image)) ∧
      (q.model.regs.eval e).get 2 = sp+80 ∧
      Early.read st (offset cur) 8 = e.base + 1024 ∧
      Early.read st (offset (cur+8)) 8 = 204 := by
  obtain ⟨_,walk,agree,k,sample,atCall,n,q,e,st,rest⟩ :=
    FindNext.Library.query checked acceptedLong routeLong fits i geom ok mapped
  exact ⟨walk,agree,k,sample,n,q,e,st,atCall.path,atCall.pc,rest⟩

theorem moved [Board] {pa : PAddr} {fw : Nat} {high : Bool}
    (i : Input machine shifted pa fw) (geom : Geometry.Suitable i.config high)
    (ok : i.tailOK image = true) (mapped : pa.toNat + shifted.size ≤ 2^39) :
    SkipEnter.Function.Agrees shifted 1244 116 1036 ∧
    SkipEnter.Function.Agrees shifted 1244 284 1036 ∧
    ∃ n q e st, program.run i.config.ram KA.nodeFind (i.commonStart image) n =
        some (jumpPc FindTail.miss,Model.atFrame q e st (Reloc.Args.memory i image)) ∧
      Early.read st (offset cur) 8 = e.base + 1040 ∧
      Early.read st (offset (cur+8)) 8 = 204 := by
  obtain ⟨_,walk,agree,k,sample,_,n,q,e,st,_,_,path,_,pos,left⟩ :=
    FindNext.Library.query checked acceptedShifted routeShifted fitsShifted i geom ok mapped
  exact ⟨walk,agree,_,q.model,e,st,path,pos,left⟩

run_cmd do
  let allowed ← Lean.collectAxioms ``Runtime.fromCertifiedStub
  for name in [``SkipEnter.Properties.Items.run,``SkipEnter.Properties.run,``SkipEnter.Function.Tree.walk,
      ``SkipEnter.Function.fromBytes,``FindNext.Called.fromBytes,``FindNext.Library.query,``returned,``moved] do
    let deps ← Lean.collectAxioms name
    let extra := deps.filter fun n => n == ``sorryAx || !allowed.contains n
    unless extra.isEmpty do throwError "{name} added proof dependencies {extra}"
end M0.SkipCpusCheck
