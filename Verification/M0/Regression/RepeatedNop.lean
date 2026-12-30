import Verification.M0.Regression.QueryLaunch
import M0.Certificates.Family.Queries.Independence
import M0.Certificates.Family.Queries.NopRun

/-! A run of 22 FDT_NOP tokens after /chosen. The reservation search
consumes the first two before re-entering nodeFind at instruction 362.
The ordinary verifier handles the entire search and both boot modes.
The isolated loop checks below exercise detection and stopping conditions. -/
namespace M0.QuerySuffix
open Lean MachCSL M0.Runtime M0.Runtime.Reloc Family M0.FileChecks
set_option maxRecDepth 65536
set_option maxHeartbeats 128000000
open M0.Artifact (image)

/-- Equal final parser states for every possible 88-byte suffix, even
with simultaneous hardware edits. Validity of the reservation query or
of the full file still depends on what the suffix encodes. -/
theorem allBytes :
    ∃ a b, ∀ (ram : RamBank) (settings : List (Setting source)) (xs : List (Payloads.Update source))
        (value : Fin (256^suffix.size)),
      let base := Payloads.patch (Setting.applyAll ram settings) xs
      let dt := Edit.write base suffix.start suffix.size value
      Queries.Search.arguments.returned image dt args.blocks a ∧
      Queries.Search.initramfs.returned image dt rd.blocks b := by
  have inside : 40 ≤ suffix.start := by decide +kernel
  have before : 40 ≤ (bank source).start := by decide +kernel
  have bound : finish source ≤ source.size := by decide +kernel
  obtain ⟨a,chosen⟩ := args.replace (List.Mem.head _) inside before bound
  obtain ⟨b,initrd⟩ := rd.replace (List.Mem.head _) inside before bound
  exact ⟨a,b,fun r s p v => ⟨chosen r s p v,initrd r s p v⟩⟩

example (value : Fin (256^suffix.size)) :
    Fdt.be (Edit.write source suffix.start suffix.size value) suffix.start suffix.size = value :=
  Edit.read_write (by unfold Edit.packed; decide +kernel) _ _ _ (by decide +kernel) value.isLt

namespace Repeat
open Family.Queries

local instance : Stack.Window := .deep

private def data := Discover.data image source
private def search := Segments.subtrees Pattern.Sweep.deep source data

-- Use a loop state proposed by the linked reader only as a test input.
-- The file proof below obtains and checks its own complete trace.
elab "nop_sample%" : term =>
  proposeCuts (scanMask source) data (Reserve.start source) Nop.restart search

private def sample := ((nop_sample% : List (Nat × Cut)).getLast?.getD (0,Reserve.start source)).2
private def offset (q : Cut) := match q.model.regs.get 11 with
  | .ptr p => p.toNat
  | _ => 0

private def total := suffix.size / 4
private def consumed := (offset sample - suffix.start) / 4
private def length := ((sample.model.regs.get 10).literal.getD 0).toNat + 4 * consumed

-- Only the file facts are computed here. Both the full run and the
-- visit from the reservation query use the same maximal-run proof.
private theorem allNops : Nop.Run source (scanMask source) suffix.start length total := by
  constructor <;> decide +kernel

private def initial (len : PAddr) :=
  Nop.cursor sample.model.regs sample.cells (BitVec.ofNat 64 suffix.start) len

theorem full :
    let s := initial (BitVec.ofNat 64 length)
    let q := Nop.finish s suffix.start length total
    search.apply Nop.restart s = some (2*total,q) ∧
      Family.advance (scanMask source) data (Cut.freeze Nop.restart s) (2*total) = some q ∧
      search.apply q.pc q.model = none := by
  have ready : Nop.Ready (initial (BitVec.ofNat 64 length)) suffix.start length :=
    ⟨rfl,rfl,rfl,rfl⟩
  obtain ⟨k,run,result⟩ := Nop.checkedSlice (d := data) (scanMask source) ready rfl rfl
    allNops.small allNops.inside allNops.signed (Nat.le_trans (by omega) allNops.room)
  rw [run.unique allNops,ite_eq_right (show total ≠ 0 by decide +kernel)] at result
  exact result

theorem loop :
    let k := total - consumed
    let q := Nop.finish sample.model (suffix.start + 4 * consumed) (length - 4 * consumed) k
    search.apply sample.pc sample.model = some (2*k,q) ∧
      Family.advance (scanMask source) data sample (2*k) = some q ∧
      offset q = suffix.start + suffix.size ∧ Fdt.word source (offset q) = 2 ∧
      search.apply q.pc q.model = none := by
  have part := allNops.drop consumed (by decide +kernel)
  have ready : Nop.Ready sample.model (suffix.start + 4 * consumed) (length - 4 * consumed) := by
    constructor <;> kernel_rfl
  obtain ⟨hit,exec,stop⟩ := part.checked (d := data) ready rfl rfl (by decide +kernel)
  rw [show Cut.freeze Nop.restart sample.model = sample by kernel_rfl] at exec
  exact ⟨hit,exec,by kernel_rfl,by kernel_rfl,stop⟩

-- A protected byte stops scanning before its token, whether at entry
-- or in the middle of a run.
private def protectedAt (j : Nat) :=
  Segments.names source data (mask := Traversal.Fields.mask source [⟨j,1⟩])

example : ∀ i : Fin 4, ((protectedAt (offset sample + i)).apply
    sample.pc sample.model).isNone = true ∧
    ((protectedAt (offset sample + 4 + i)).apply sample.pc sample.model).map Prod.fst =
      some 2 := by decide +kernel

private def fromFirst (len : PAddr) := search.apply Nop.restart (initial len)

example : (fromFirst 7).isNone = true ∧ (fromFirst 8).map Prod.fst = some 2 ∧
    (fromFirst 0x8000000000000000).isNone = true := by decide +kernel

verify_input source as padded

example : paddedPlan.map (·.resources) = some ⟨⟨0x80000000,0x08000000⟩,[0]⟩ := by kernel_rfl
example : paddedPlan.any (fun p => p.supervisor.isSome && p.reset.isSome) = true := by kernel_rfl

run_cmd do
  let some body := (← getConstInfo ``paddedReservations).value? (allowOpaque := true)
    | throwError "Missing reservation query"
  unless body.getUsedConstants.contains ``Segments.subtrees do
    throwError "The padded launch did not use the automatic segment rules"
  let allowed ← Lean.collectAxioms ``Runtime.fromCertifiedStub
  for proof in [``Nop.rule,``Nop.checkedSlice,``Nop.Run.checked,``allBytes,``full,``loop,``padded] do
    unless ← Archive.permitted allowed proof do throwError "{proof} added proof dependencies"

end Repeat
end M0.QuerySuffix
