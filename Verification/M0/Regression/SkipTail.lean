import Verification.M0.Regression.RejectedSibling
import M0.Certificates.Family.Queries.SkipTail.Link
import M0.Certificates.Family.Queries.Boundary

/-! The prefix ends just after the first child. Derive the remainder
from the local FDT tokens, without using the last diagnostic cut. -/
namespace M0.SkipTailChecks
open Lean MachCSL M0.Runtime M0.Runtime.Reloc Family Family.Queries M0.RejectedSiblingChecks
open M0.Artifact (image)

set_option maxHeartbeats 64000000
set_option maxRecDepth 65536
local instance : Stack.Window := .whole

private def data := Reloc.Args.data image tree
private def entry := parts[3].2

private theorem before : Cut.advance data (Reloc.Args.start tree) 3657 = some entry :=
  Rejected.checked.take route 3 (by decide)

private def address (r : BitVec 5) :=
  match entry.model.regs.get r with
  | .lit a => a
  | _ => 0

theorem reachesSibling [Board] {pa : PAddr} {fw : Nat}
    (i : Input machine tree pa fw) {high : Bool}
    (geom : Geometry.Suitable i.config high) (ok : i.tailOK image = true)
    (mapped : pa.toNat + tree.size ≤ 2^39) :
    ∃ t, program.run i.config.ram KA.nodeFind (i.commonStart image) 3663 =
      some (Diagnostic.sibling,t) ∧ t.regs.get 10 = 3344 ∧ t.regs.get 12 = 1 ∧
        t.regs.get 13 = 0x02000000 ∧ t.regs.get 14 = 0x01000000 := by
  obtain ⟨nop,tail,room⟩ := SkipTail.ofBytes (dt := tree) (mask := scanMask tree)
    (j := 1024) (limit := 4376) (stop := 1028) (kind := .child)
    (by decide +kernel) (by kernel_rfl) (by kernel_rfl) (by decide +kernel)
  apply SkipTail.query (sp := address 2) (cur := address 8)
    (j := 1024) (limit := 4376) (stop := 1028) (kind := .child) (mask := scanMask tree)
    i geom ok mapped before
  · kernel_rfl
  · constructor <;> unfold SkipTail.Writable <;> decide +kernel
  · constructor <;> kernel_rfl
  · exact nop
  · exact tail
  · decide +kernel
  · exact room
  · decide

open M0.ConfigChecks M0.FileChecks
open M0.Regression (rawBytes fileExpr word)

/- Place two NOPs before a closing END_NODE in the original fixture.
Use the same stack locations with the cursor and length for this input. -/
elab "padded_close%" : term => do
  let raw := rawBytes dt2
  let pos := Fdt.word dt2 8 + 964
  let shifted := MachCSL.Binary.File.pack (raw.extract 0 pos ++ word 4 ++ word 4 ++
    raw.extract pos raw.size)
  return fileExpr (Edit.write (Edit.write (Edit.write shifted 4 4 shifted.size)
    12 4 (Fdt.word dt2 12 + 8)) 36 4 (Fdt.word dt2 36 + 8))

private def closed : File := padded_close%

private theorem discovered : Runtime.discover closed = some ⟨⟨0x80000000,2^26⟩,[0,1]⟩ := by
  kernel_rfl

private def closing : Model :=
  ⟨entry.model.regs.set 10 (.lit 3360), SkipTail.saved entry.model.cells (address 8) 1020 3360⟩

private theorem reachesRestore :
    ∃ t, Family.run (scanMask closed) (Reloc.Args.data image closed)
      SkipTail.afterChild closing 8 = some (SkipTail.restore,t) ∧
      SkipTail.Result t (address 2) (address 8) 1028 3348 .endNode := by
  obtain ⟨nop,tail,room⟩ := SkipTail.ofBytes (dt := closed) (mask := scanMask closed)
    (j := 1020) (limit := 4380) (stop := 1028) (kind := .endNode)
    (by decide +kernel) (by kernel_rfl) (by kernel_rfl) (by decide +kernel)
  have path := SkipTail.run (dt := closed) (d := Reloc.Args.data image closed)
    (mask := scanMask closed) (sp := address 2) (cur := address 8) (s := closing)
    (j := 1020) (limit := 4380) (stop := 1028) (kind := .endNode)
    ⟨rfl,rfl,by decide +kernel⟩
    (by constructor <;> unfold SkipTail.Writable <;> decide +kernel)
    (by constructor <;> kernel_rfl)
    nop tail room (by decide)
  obtain ⟨t,run,post,_⟩ := path
  exact ⟨t,run,post⟩

run_cmd do
  let allowed ← Lean.collectAxioms ``Runtime.fromCertifiedStub
  for name in [``Fdt.walk_token,``Fdt.walk_unpad,``SkipTail.ofBytes,``SkipTail.query,
      ``reachesSibling,``discovered,``reachesRestore] do
    let deps ← Lean.collectAxioms name
    let extra := deps.filter fun n => n == ``sorryAx || !allowed.contains n
    unless extra.isEmpty do throwError "{name} added proof dependencies {extra}"
end M0.SkipTailChecks
