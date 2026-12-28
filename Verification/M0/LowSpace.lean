import Verification.M0.Launch
import M0.Safety.Minimum

/-! Choose a low DTB window large enough for the actual file. Prove
that a bank extending past 4 GiB can always use the low window when the
image, AP pages and low descriptor fallback fit at the boundary. -/
namespace M0.FileChecks
open MachCSL M0.Runtime M0.Runtime.Geometry DtbPlacement
open M0.Artifact (image)

set_option maxHeartbeats 2400000
set_option maxRecDepth 65536

def highGap (bytes : Nat) := max windowBytes (fileGap bytes)

/-- This check is independent of RAM size, IDs and all DTB contents.
It guarantees enough low space even when neither high span fits
the metadata array. Larger inputs still use the placement search. -/
def LowSpace (n bytes : Nat) : Prop :=
  let gap := highGap bytes
  imageEnd + 2 * gap + 1 ≤ 2^32 ∧
    62 * (arenaEnd n + gap) + 2^32 + gap + rounding devBound ≤ 62 * 2^32 + devBound

instance (n bytes : Nat) : Decidable (LowSpace n bytes) := by
  unfold LowSpace
  infer_instance

/-- In a bank entirely below 4 GiB the exact size test never needs
a separate bound on file length or CPU count. -/
def SizeBoundApplies (r : Resources) (bytes : Nat) :=
  r.ram.limit ≤ 2^32 ∨ LowSpace r.ids.length bytes

instance (r : Resources) (bytes : Nat) : Decidable (SizeBoundApplies r bytes) := by
  unfold SizeBoundApplies
  infer_instance

variable {bytes n k base fw : Nat} {r : Resources} {dt : File}

theorem highGap_spec (bytes : Nat) :
    highGap bytes % 4096 = 0 ∧ bytes + 4096 ≤ highGap bytes := by
  have ⟨a,b,_⟩ := gap_spec bytes
  unfold highGap windowBytes
  omega

theorem LowSpace.shorten (space : LowSpace n bytes) (less : k ≤ n) : LowSpace k bytes := by
  have mono : arenaEnd k ≤ arenaEnd n := Nat.add_le_add_left (apBytes_mono less) _
  unfold LowSpace at *
  exact ⟨space.1,Nat.le_trans (by omega) space.2⟩

/-- The previous 2 MiB test implies the new one, even for the
largest count the decoder could return at this file length. -/
theorem LowSpace.standard (len : bytes + 4096 ≤ windowBytes) (count : 40 + 8 * n ≤ bytes) :
    LowSpace n bytes := by
  have bound : n ≤ (windowBytes - 4096 - 40) / 8 := by omega
  apply LowSpace.shorten _ bound
  have eq : highGap bytes = windowBytes := Nat.max_eq_left (gap_le (by decide) len)
  unfold LowSpace
  rw [eq]
  decide +kernel

theorem SizeBoundApplies.standard (read : Runtime.discover dt = some r)
    (len : dt.size + 4096 ≤ windowBytes) : SizeBoundApplies r dt.size :=
  .inr (LowSpace.standard len (discover_bytes read))

private theorem LowSpace.cost (space : LowSpace n bytes) (lo : devBound ≤ base)
    (before : base < imageStart) :
    arenaEnd n + highGap bytes ≤ 2^32 ∧
    64 * (arenaEnd n + highGap bytes) + rounding base ≤ 63 * 2^32 + base ∧
    62 * (arenaEnd n + highGap bytes) + 2^32 + highGap bytes + rounding base ≤
      62 * 2^32 + base := by
  have drift : rounding base + devBound ≤ rounding devBound + base := by
    unfold rounding
    omega
  have endp : imageStart < imageEnd := by decide +kernel
  obtain ⟨e,h⟩ := space
  omega

theorem LowSpace.least (space : LowSpace n bytes) (lo : devBound ≤ base)
    (page : base % 4096 = 0) (before : base < imageStart) :
    leastBytes base n bytes ≤ 2^32 - base := by
  obtain ⟨_,charge,_⟩ := space.cost lo before
  have endp : imageStart < imageEnd := by decide +kernel
  have start : imageStart = devBound + windowBytes := by decide +kernel
  have win := space.1
  have file : fileGap bytes ≤ highGap bytes := Nat.le_max_right ..
  have floor : windowBytes ≤ highGap bytes := Nat.le_max_left ..
  unfold arenaEnd rounding at charge
  apply (least_iff (by omega : (2^32-base) % 4096 = 0)).mpr
  omega

theorem LowSpace.range (space : LowSpace n bytes) (pos : 0 < n)
    (lo : devBound ≤ base) (page : base % 4096 = 0) (before : base < imageStart)
    (stub : Reset.pc.toNat + Reset.size ≤ base + fw) (upper : base + fw ≤ imageStart) :
    RamRange image base (2^32-base) n fw (highGap bytes) := by
  obtain ⟨arena,cost,charge⟩ := space.cost lo before
  have endp : imageStart < imageEnd := by decide +kernel
  have start : imageStart = devBound + windowBytes := by decide +kernel
  have win := space.1
  have gap : windowBytes ≤ highGap bytes := Nat.le_max_left ..
  have elf : ∀ s ∈ image.segments, imageStart ≤ s.pa ∧ s.pa + s.memsz ≤ imageEnd := by
    decide +kernel
  refine ⟨pos,page,before,stub,by omega,?_,by omega,by omega,arena,by omega,charge⟩
  intro s mem
  obtain ⟨l,h⟩ := elf s mem
  constructor <;> omega

end M0.FileChecks
