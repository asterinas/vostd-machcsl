import Verification.M0.Plan

/-! Plan a launch without traversing the target structure block.
The first path reads the verified source offsets. The second works
directly on the hardware values before encoding a tree. -/
namespace M0.FileChecks
open MachCSL M0.Runtime M0.Runtime.Reloc Family
open M0.Artifact (image)

set_option maxHeartbeats 8000000
set_option maxRecDepth 65536

variable {src tree : File} (t : CpuTable src)
    (u : Uniform image src) (valid : t.Valid)
    {wanted reserve : Option Nat}

/-- No result here means a layout miss. A successful table lookup
may itself return a proposal with one or both modes unavailable. -/
def fromTable (tree : File) (wanted reserve : Option Nat := none) : Option Proposal :=
  if t.accepts tree then some (planFor src (t.extract tree) wanted reserve) else none

include u valid in
theorem fromTable_eq :
    fromTable t tree wanted reserve =
      if Raw.compatible src tree then propose tree wanted reserve else none := by
  simp only [fromTable,t.accepts_iff u valid]
  split
  · rename_i h
    exact (propose_of_read (t.external u valid ((t.accepts_iff u valid).mpr h))
      (Agreement.check (Bool.and_eq_true_iff.mp h).1).size wanted reserve).symm
  rfl

include u valid in
theorem checkedTable {answer : Proposal}
    (check : fromTable t tree wanted reserve = some answer) :
    BootFile tree ∧ propose tree wanted reserve = some answer := by
  rw [fromTable_eq t u valid] at check
  split at check
  · rename_i h
    exact ⟨BootFile.of_profile u h,check⟩
  contradiction

variable [Board] [Reset.StubWindow] {hlc : Iris.HasLC}
    {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]

include u valid in
theorem table_result (ok : t.accepts tree = true) :
    Result (GF := GF) tree wanted reserve (some (planFor src (t.extract tree) wanted reserve)) := by
  obtain ⟨file,eq⟩ := checkedTable t u valid (tree := tree) (wanted := wanted) (reserve := reserve)
    (answer := planFor src (t.extract tree) wanted reserve) (by simp [fromTable,ok])
  rw [← eq]
  exact file.result

include u valid in
/-- The planner needs no DTB bytes from the particular hardware.
Arbitrary protected device payloads share exactly the same proposal. -/
theorem hardware_result (safe : Payloads.protects src = true)
    (hw : Hardware) (enc : hw.encodable (Fdt.memoryWidths src))
    (xs : List (Payloads.Update src)) :
    Result (GF := GF) (t.patched hw xs) wanted reserve
      (some (planFor src (hw.resources t.rows.length) wanted reserve)) := by
  have file : BootFile (t.patched hw xs) :=
    BootFile.of_profile u (u.patched (t.compatible hw u valid) xs)
  have bytes : (t.patched hw xs).size = src.size := (Payloads.size _ xs).trans (t.size hw valid)
  rw [← propose_of_read (t.decode_patched hw u valid safe enc xs) bytes]
  exact file.result

end M0.FileChecks
