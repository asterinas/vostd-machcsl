import Verification.M0.Regression.RejectedRootNop
import M0.Certificates.Family.Queries.FindTail.Link
import M0.Certificates.Family.Queries.Boundary

/-! The final test for the next root child in the long argument query. -/
namespace M0.FindTailCheck
open Lean MachCSL M0.Runtime M0.Runtime.Reloc Family M0.FileChecks Family.Queries M0.RejectedRootNop
open M0.Artifact (image)
open M0.RelocatedSuffix (long)
local instance : Stack.Window := .whole
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

private def data := Reloc.Args.data image long
private def cur : PAddr := KA.sp-0x31b0
private def out : PAddr := KA.sp-0x31e8
theorem reaches :
    ∃ n t q, Cut.advance data (Reloc.Args.start long) n = some t ∧
      t.pc = FindTail.inspect ∧
      Cut.advance data (Reloc.Args.start long) (n+9) = some q ∧
      q.pc = FindTail.restore ∧ FindTail.Result t.model q.model cur out 1028 1228 := by
  obtain ⟨n,t,q,_,miss⟩ := route
  exact ⟨n,t,q,FindNext.Lower.advance miss.test.path,miss.test.pc,
    FindNext.Lower.advance miss.restore,miss.pc,miss.state⟩

/-- At the restore block a0 holds a length. Two blocks later the
caller sees the zero result and enters the missing-node branch. -/
theorem returned [Board] {pa : PAddr} {fw : Nat} {high : Bool}
    (i : Input machine long pa fw) (geom : Geometry.Suitable i.config high)
    (ok : i.tailOK image = true) (mapped : pa.toNat + long.size ≤ 2^39) :
    ∃ n r st t, program.run i.config.ram KA.nodeFind (i.commonStart image) (n+9) =
        some (FindTail.restore,⟨r,Reloc.Args.memory i image st⟩) ∧
      r.get 10 = 196 ∧ r.get 14 = 0x01000000 ∧ Early.read st (offset out) 8 = 0 ∧
      program.run i.config.ram FindTail.restore ⟨r,Reloc.Args.memory i image st⟩ 2 =
        some (argsStop,t) ∧ t.regs.get 10 = 0 := by
  obtain ⟨n,_,q,_,miss⟩ := route
  obtain ⟨e,st,pre,_,mem⟩ := Reloc.Args.runTo i geom ok mapped (FindNext.Lower.advance miss.restore)
  rw [miss.pc] at pre
  obtain ⟨t,path,zero⟩ := miss.branch i geom ok mapped
  rw [Replay.Program.run_add,pre,Option.bind_some] at path
  have slot : Reloc.lookup (offset (out+0)) 8 q.model.cells = some (.lit 0) := by
    rw [miss.state.cells,FindTail.written]
    change Reloc.lookup (offset (SkipComparison.site.out+0)) 8 _ = _
    rw [Cell.put,Reloc.lookup,ite_eq_left ⟨rfl,rfl⟩]
  have result := mem.lookup slot
  rw [show out+(0:PAddr) = out from BitVec.add_zero _,Reloc.trunc8] at result
  exact ⟨n,q.model.regs.eval e,st,t,pre,by rw [Regs.eval_get,miss.state.left];rfl,
    by rw [Regs.eval_get,miss.state.child];rfl,result,path,zero⟩

run_cmd do
  let allowed ← Lean.collectAxioms ``Runtime.fromCertifiedStub
  for name in [``reaches,``returned,``FindTail.immediate,``FindTail.append,``FindTail.query] do
    unless ← Archive.permitted allowed name do throwError "{name} added proof dependencies"

end M0.FindTailCheck
