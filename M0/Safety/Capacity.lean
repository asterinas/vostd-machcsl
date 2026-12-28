import M0.Safety.Placement

/-! A boot layout that fits a positive upper bound on the enabled CPU
count also fits every smaller nonempty selection. The AP table and the
local copies shrink. The descriptor allocation can keep using the same
high span or fit in the larger remaining low pool. -/
namespace M0.Runtime
open MachCSL M0.Regions.Normalize

namespace Geometry

theorem apBytes_mono {n k : Nat} (le : n ≤ k) : apBytes n ≤ apBytes k := by
  unfold apBytes
  omega

theorem metaStart_mono (b : BootConfig) {n : Nat} (le : n ≤ b.harts) :
    metaStart {b with harts := n} ≤ metaStart b := by
  have h := apBytes_mono le
  rw [apBytes_eq,apBytes_eq] at h
  unfold metaStart copyStart copiesStart
  simp only [Nat.add_assoc]
  exact Nat.add_le_add_left h _

theorem room_mono {b : BootConfig} {n : Nat} (ok : room b) (le : n ≤ b.harts) :
    room {b with harts := n} := by
  have small := metaStart_mono b le
  refine ⟨Nat.le_trans small ok.1,?_⟩
  rcases ok.2 with low | high
  · exact Or.inl (Nat.le_trans (Nat.add_le_add_right small _) low)
  · exact Or.inr high

theorem Suitable.shrink {b : BootConfig} {n : Nat} (ok : Suitable b) (valid : b.Valid)
    (pos : 0 < n) (le : n ≤ b.harts) : Suitable {b with harts := n} := by
  have fits : BootConfig.Valid {b with harts := n} := {valid with hartsPos := pos}
  have enough := room_mono ((room_iff valid ok.before).mpr (minimum_iff.mp ok.capacity).1) le
  exact ⟨ok.before,ok.after,minimum_iff.mpr
    ⟨(room_iff fits ok.before).mp enough,(minimum_iff.mp ok.capacity).2⟩⟩

end Geometry

/-- The numeric placement and ELF checks at a maximum count. IDs
and the choice of a particular boot hart are separate inputs. -/
def LaunchCapacity (m : MachineConfig) (img : Image) (bytes : Nat) (ram : RamBank)
    (n : Nat) (pa : PAddr) (fw : Nat) : Prop :=
  let b : BootConfig := ⟨ram,n,fw,ram.limit-pa.toNat,bytes⟩
  pa.toNat < ram.limit ∧ b.SupportedBy m ∧ img.fits b = true ∧
    Reset.pc.toNat + Reset.size ≤ b.kernelFloor ∧ Geometry.Suitable b

variable {m : MachineConfig} {img : Image} {bytes fw n k : Nat} {ram : RamBank} {pa : PAddr}

instance : Decidable (LaunchCapacity m img bytes ram n pa fw) := by
  unfold LaunchCapacity
  infer_instance

theorem LaunchCapacity.shrink (ok : LaunchCapacity m img bytes ram n pa fw)
    (pos : 0 < k) (le : k ≤ n) : LaunchCapacity m img bytes ram k pa fw := by
  obtain ⟨place,sup,elf,stub,geo⟩ := ok
  exact ⟨place,⟨{sup.valid with hartsPos := pos},Nat.le_trans le sup.harts,sup.bank⟩,
    elf,stub,geo.shrink sup.valid pos le⟩

end M0.Runtime
