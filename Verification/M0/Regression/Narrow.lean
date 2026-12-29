import Verification.M0.External
import M0.Safety.Reconstruct
import Verification.M0.Output
import Verification.M0.Regression.Bytes

/-! Replace the root cell counts and physically shorten the memory tuple
in the single-hart fixture. Give the CPU a two-cell reg property. The
file must pass the same cold verifier as an external input. -/
namespace M0.NarrowChecks
open Lean MachCSL M0.Runtime M0.Runtime.Reloc Family M0.FileChecks M0.ConfigChecks
open M0.Artifact (image)
open M0.Regression (rawBytes fileExpr word)

set_option maxRecDepth 65536
set_option maxHeartbeats 128000000

elab "memory_tuple% " addr:num ", " size:num : term => do
  let some w := Fdt.Widths.ofCounts addr.getNat size.getNat
    | throwError "Invalid tuple widths"
  let bytes := rawBytes dt1
  let adjust := fun v => word (v - 16 + w.length)
  let data := bytes.extract 0 4 ++ adjust dt1.size ++ bytes.extract 8 12 ++
    adjust (Fdt.word dt1 12) ++ bytes.extract 16 36 ++ adjust (Fdt.word dt1 36) ++
    bytes.extract 40 76 ++ word addr.getNat ++ bytes.extract 80 92 ++ word size.getNat ++
    bytes.extract 96 536 ++ word w.length ++ bytes.extract 540 544 ++
    bytes.extract (552 - w.address.bytes) 552 ++ bytes.extract (560 - w.size.bytes) 560 ++
    bytes.extract 560 bytes.size
  let some tree := M0.Regression.twoCellIds (MachCSL.Binary.File.pack data)
    | throwError "Invalid CPU register layout"
  return fileExpr tree

def small : File := memory_tuple% 1, 1
def longAddress : File := memory_tuple% 2, 1
def longSize : File := memory_tuple% 1, 2

theorem original : Runtime.discover small = some ⟨⟨0x80000000,2^27⟩,[0]⟩ := by kernel_rfl

example : Runtime.discover longAddress = Runtime.discover small := by decide +kernel
example : Runtime.discover (withBank longSize ⟨0x80000000,2^33⟩) =
    some ⟨⟨0x80000000,2^33⟩,[0]⟩ := by kernel_rfl
example : Runtime.discover (withBank longAddress ⟨0x180000000,2^27⟩) =
    some ⟨⟨0x180000000,2^27⟩,[0]⟩ := by kernel_rfl

-- A tuple of the right total length can still have the wrong widths.
example : (bank longAddress).size = (bank longSize).size := by decide +kernel
example : (bankSignature longAddress == bankSignature longSize) = false := by kernel_rfl
example : Runtime.discover (Edit.write small 76 4 3) = none := by kernel_rfl
example : Runtime.discover (Edit.write small 92 4 2) = none := by kernel_rfl

theorem parsed (ram : RamBank) (base : ram.base < 2^32) (size : ram.size < 2^32) :
    Runtime.discover (withBank small ram) = some ⟨ram,[0]⟩ := by
  have w : Fdt.memoryWidths small = ⟨.one,.one⟩ := by kernel_rfl
  exact discover_withBank (by decide +kernel) (by decide +kernel)
    (by unfold Edit.packed; decide +kernel) (by kernel_rfl) (by kernel_rfl) original
    (by rw [w]; exact base) (by rw [w]; exact size)

private theorem empty : VerifiedLayouts image [] := by simp [VerifiedLayouts]

verify_input small using [] empty as selected

example : selectedPlan.any (fun p => p.supervisor.isSome && p.reset.isSome) = true := by
  kernel_rfl

def checked : Family.Template image small (FromFile.harts small) selectedFileISA.masks :=
  ⟨selectedFileCertificate,⟨by kernel_rfl,by kernel_rfl,by decide +kernel,by decide +kernel⟩⟩

theorem resized (ram : RamBank) (base : ram.base < 2^32) (size : ram.size < 2^32) :
    BootFile (withBank small ram) := by
  intro r read _
  obtain rfl := Option.some.inj (read.symm.trans (parsed ram base size))
  change Nonempty (Reloc.Certificate image (withBank small ram) [0].length)
  rw [← show FromFile.harts small = [0].length from FromFile.harts_eq original]
  exact ⟨checked.forBank ram⟩

theorem log [Board] [Reset.StubWindow] {hlc : Iris.HasLC}
    {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (ram : RamBank) (base : ram.base < 2^32) (size : ram.size < 2^32) :
    LogSafety (GF := GF) (withBank small ram) := (resized ram base size).log

-- The same single-hart scan supports arbitrary hardware assignments and
-- payload patches. A one-cell size is essential here. Dropping its high
-- word would make a four-GiB bank look empty to the kernel.
private def table : CpuTable small := (CpuTable.read small).get (by kernel_rfl)
private theorem valid : table.Valid := by decide +kernel

private theorem profile : Uniform image small :=
  .single (c := selectedFileCertificate) (i := (Feature.Canonical.offsets small).headD 0)
    ⟨⟨by kernel_rfl,by kernel_rfl,Feature.Canonical.positions_rounds small _,
      by kernel_rfl,by decide +kernel⟩,by decide +kernel⟩ (by kernel_rfl) (by kernel_rfl)

theorem readback (hw : Hardware) (xs : List (Payloads.Update small)) :
    Runtime.discover (table.patched hw xs) = some (hw.resources table.rows.length) ↔
    hw.ram.base < 2^32 ∧ hw.ram.size < 2^32 := by
  rw [table.decode_patched_iff hw profile valid (by kernel_rfl),
    show Fdt.memoryWidths small = ⟨.one,.one⟩ by kernel_rfl]
  rfl

example (hw : Hardware) (xs : List (Payloads.Update small)) (large : 2^32 ≤ hw.ram.size) :
    Runtime.discover (table.patched hw xs) ≠ some (hw.resources table.rows.length) :=
  fun read => Nat.not_lt_of_ge large ((readback hw xs).mp read).2

theorem configured [Board] [Reset.StubWindow] {hlc : Iris.HasLC}
    {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (hw : Hardware) (width : hw.ram.base < 2^32 ∧ hw.ram.size < 2^32)
    (xs : List (Payloads.Update small)) :
    Runtime.discover (table.patched hw xs) = some (hw.resources table.rows.length) ∧
    LogSafety (GF := GF) (table.patched hw xs) :=
  ⟨(readback hw xs).mpr width,
    (BootFile.of_profile profile (profile.patched (table.compatible hw profile valid) xs)).log⟩

theorem reconstruct (target : File) :
    Raw.compatible small target = true ↔
      ∃ hw : Hardware, hw.encodable (Fdt.memoryWidths small) ∧
        ∃ xs : List (Payloads.Update small), SameBytes (table.patched hw xs) target :=
  table.compatible_iff_generated profile valid (by decide +kernel)

run_cmd do
  let allowed ← Lean.collectAxioms ``Runtime.fromCertifiedStub
  for name in [``selectedFile, ``selected, ``parsed, ``resized, ``log,
      ``readback, ``configured, ``reconstruct] do
    let deps ← Lean.collectAxioms name
    let extra := deps.filter fun n => n == ``sorryAx || !allowed.contains n
    unless extra.isEmpty do throwError "{name} added proof dependencies {extra}"

end M0.NarrowChecks
