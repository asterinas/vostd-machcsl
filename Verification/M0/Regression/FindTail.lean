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
private def sample := parts[1].2

private theorem frame : FindTail.Frame data cur out := by
  constructor <;> unfold SkipTail.Writable <;> decide +kernel

private theorem input : FindTail.Input data sample.model cur out 1024 (1228-1024) := by
  constructor <;> kernel_rfl

private theorem tags : SkipTail.Word long (scanMask long) 1024 4 ∧
    SkipTail.Tail long (scanMask long) (1024+4) 1028 .child ∧ 1028+4 ≤ 1228 :=
  SkipTail.ofBytes (limit := 1228) (by decide +kernel) (by kernel_rfl)
    (by kernel_rfl) (by decide +kernel)

private theorem entry : Cut.advance data (Reloc.Args.start long) 2342 = some sample :=
  route.take 1 (by decide)

theorem reaches : ∃ q, Cut.advance data (Reloc.Args.start long) 2351 = some q ∧
    q.pc = FindTail.restore ∧ FindTail.Result sample.model q.model cur out 1028 1228 :=
  FindTail.append (limit := 1228) entry (by kernel_rfl) ⟨rfl,rfl,by decide +kernel⟩
    frame input tags.1 tags.2.1 tags.2.2 (by decide)

/-- At the restore block a0 holds a length. Two blocks later the
caller sees the zero result and enters the missing-node branch. -/
theorem returned [Board] {pa : PAddr} {fw : Nat} {high : Bool}
    (i : Input machine long pa fw) (geom : Geometry.Suitable i.config high)
    (ok : i.tailOK image = true) (mapped : pa.toNat + long.size ≤ 2^39) :
    ∃ r st t, program.run i.config.ram KA.nodeFind (i.commonStart image) 2351 =
        some (FindTail.restore,⟨r,Reloc.Args.memory i image st⟩) ∧
      r.get 10 = 196 ∧ r.get 14 = 0x01000000 ∧ Early.read st (offset out) 8 = 0 ∧
      program.run i.config.ram FindTail.restore ⟨r,Reloc.Args.memory i image st⟩ 2 =
        some (argsStop,t) ∧ t.regs.get 10 = 0 := by
  obtain ⟨r,st,pre,left,tag,zero⟩ := FindTail.query (limit := 1228)
    i geom ok mapped entry (by kernel_rfl) frame input tags.1 tags.2.1
    (by decide +kernel) tags.2.2 (by decide)
  obtain ⟨t,_,path,miss,_⟩ := RejectedRootNop.reaches i geom ok mapped
  change program.run _ _ _ (2351+2) = _ at path
  change program.run _ _ _ 2351 = _ at pre
  simp only [Replay.Program.run_add,pre,Option.bind_some] at path
  exact ⟨r,st,t,pre,left,tag,zero,path,miss⟩

run_cmd do
  let allowed ← Lean.collectAxioms ``Runtime.fromCertifiedStub
  for name in [``reaches,``returned,``FindTail.immediate,``FindTail.append,``FindTail.query] do
    unless ← Archive.permitted allowed name do throwError "{name} added proof dependencies"

end M0.FindTailCheck
