import Verification.M0.Minimum

/-! Vary the entire RAM bank and the enabled subset of a checked
hardware layout. The size bound is independent of the bank's end,
the CPU numbering, clock and unobserved device data. -/
namespace M0.FileChecks
open MachCSL M0.Runtime M0.Runtime.Reloc Family Geometry
open M0.Artifact (image)

set_option maxHeartbeats 8000000
set_option maxRecDepth 65536

variable [Board] [Reset.StubWindow] {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors}
    [MachGS hlc GF] [CurCtx]

/-- The inequalities characterize existence of a launch under the
checked input conditions. The positive case also supplies the proof
for a particular address, and for the encoded firmware at that address. -/
structure BankResult (tree : File) (ram : RamBank) (fw hid minimum : Nat) : Prop where
  handoff : minimum ≤ ram.size ↔ ∃ pa, LaunchConditions machine image tree pa fw hid
  stub : (minimum ≤ ram.size ∧ hid < 2^11) ↔
    ∃ a : Reset.Args, ResetConditions machine image tree fw a ∧ a.hid.toNat = hid
  supervisor : minimum ≤ ram.size →
    SupervisorSafety (GF := GF) image tree (placement ram tree.size) fw hid
  reset : minimum ≤ ram.size → hid < 2^11 →
    ResetSafety (GF := GF) image tree fw (Reset.forBoot hid (placement ram tree.size))

theorem BootFile.bank {dt : File} {r : Resources} {fw hid : Nat}
    (file : BootFile dt) (read : Runtime.discover dt = some r) (space : SizeBoundApplies r dt.size)
    (host : r.Covered machine) (base : r.ram.base % 4096 = 0) (size : r.ram.size % 4096 = 0)
    (before : r.ram.base < imageStart) (lower : Reset.pc.toNat + Reset.size ≤ r.ram.base + fw)
    (upper : r.ram.base + fw ≤ imageStart) (distinct : r.ids.Nodup) (on : hid ∈ r.ids) :
    BankResult (GF := GF) dt r.ram fw hid (leastBytes r.ram.base r.ids.length dt.size) := by
  have enough : leastBytes r.ram.base r.ids.length dt.size ≤ r.ram.size ↔
      Feasible machine dt r fw hid :=
    ⟨fun bound => ⟨host,base,size,before,lower,upper,distinct,on,bound⟩,
      fun ok => ok.2.2.2.2.2.2.2.2⟩
  exact ⟨enough.trans (feasible_iff read space),
    (and_congr enough Iff.rfl).trans (feasible_reset_iff read space),
    fun bound => file.at_minimum read space (enough.mp bound),
    fun bound => file.reset_at_minimum read space (enough.mp bound)⟩

theorem hardware_bank {src : File} (t : CpuTable src) (u : Uniform image src) (ok : t.Valid)
    (payloads : Payloads.protects src = true) (hw : Hardware)
    (space : SizeBoundApplies (hw.resources t.rows.length) src.size)
    (xs : List (Payloads.Update src)) (hid : Nat)
    (host : (hw.resources t.rows.length).Covered machine)
    (base : hw.ram.base % 4096 = 0) (size : hw.ram.size % 4096 = 0)
    (before : hw.ram.base < imageStart)
    (distinct : (hw.resources t.rows.length).ids.Nodup)
    (on : hid ∈ (hw.resources t.rows.length).ids) :
    BankResult (GF := GF) (t.patched hw xs) hw.ram (imageStart - hw.ram.base) hid
      (leastBytes hw.ram.base (hw.resources t.rows.length).ids.length src.size) := by
  have file : BootFile (t.patched hw xs) :=
    BootFile.of_profile u (u.patched (t.compatible hw u ok) xs)
  have top : hw.ram.limit < 2^64 := Nat.lt_of_le_of_lt host.2.2 ramLimit_lt
  have enc : hw.encodable := by
    unfold RamBank.limit at top
    unfold Hardware.encodable
    omega
  have read := t.decode_patched hw u ok payloads enc xs
  have bytes : (t.patched hw xs).size = src.size := (Payloads.size _ xs).trans (t.size hw ok)
  have floor : hw.ram.base + (imageStart - hw.ram.base) = imageStart := by omega
  have lower : Reset.pc.toNat + Reset.size ≤ imageStart := by decide +kernel
  rw [← bytes]
  exact file.bank read (by rw [bytes]; exact space) host base size before
    (Nat.le_trans lower (Nat.le_of_eq floor.symm)) (Nat.le_of_eq floor) distinct on

end M0.FileChecks
