import M0.Runtime.Metadata.Mark.Geometry
import M0.Memory.FrameMeta.Extrema.Proof

/-! The region end in a2 is computed by an RV64 ADD. The indirect
dispatch chooses which non-usable descriptor to create. At each
target the physical start in a1 is raised to the tracked minimum. -/
namespace M0.Runtime.Metadata.Mark
open MachCSL FrameMeta Allocation M0.Regions.Normalize

set_option maxRecDepth 32768
set_option maxHeartbeats 800000

def classify (tag : BitVec 8) : Option Kind :=
  match tag.toNat with
  | 1 => some .unknown
  | 4 => some .kernel
  | 5 => some .dtb
  | _ => none

def clip (b : BootConfig) (r : Region) : Scan.Interval :=
  ⟨max (Track.region b).start r.start,r.start + r.size⟩

instance (b : BootConfig) (k : Kind) : Decidable (enabled b k) := by unfold enabled; infer_instance

/-- Stack of completed calls, with the most recent at the head. -/
def finished (b : BootConfig) : List Kind :=
  if enabled b .unknown then [.unknown,.kernel,.dtb] else [.kernel,.dtb]

variable {b : BootConfig} {k : Kind} {r : Region}

theorem endNat (p : Plan b) (mem : r ∈ (layoutFor b).regions) :
    (r.start + r.size).toNat = r.stop := by
  rw [BitVec.toNat_add]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (p.layout.partition.bounds.2 r mem).2 p.layout.top)

theorem tags (mem : r ∈ (layoutFor b).regions) : r.tag ∈ [1,4,5,8] := by
  simp only [RegionLayout.regions,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with h | h | h | h | h | h <;> subst r <;> simp [RegionLayout.main,M0.Regions.Normalize.span]

private theorem sum {a z : Nat} (h : a < z) (tag : BitVec 8) :
    (M0.Regions.Normalize.span a z tag).start + (M0.Regions.Normalize.span a z tag).size = BitVec.ofNat 64 z := by
  simp only [M0.Regions.Normalize.span]
  rw [BitVec.add_comm,← BitVec.ofNat_add,Nat.sub_add_cancel (Nat.le_of_lt h)]

theorem clipped (p : Plan b) (mem : r ∈ (layoutFor b).regions)
    (h : classify r.tag = some k) : clip b r = interval b k := by
  simp only [RegionLayout.regions,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with eq | eq | eq | eq | eq | eq <;> subst r
  · cases h
    rw [clip,sum p.layout.low,BitVec.max_def]
    change Scan.Interval.mk (if trackedStart b ≤ 0 then 0 else trackedStart b) b.base =
      ⟨trackedStart b,b.base⟩
    split
    · next lo => rw [show trackedStart b = 0 from BitVec.eq_of_toNat_eq (Nat.eq_zero_of_le_zero lo)]
    rfl
  · contradiction
  · cases h
    rw [clip,sum p.layout.kernel,BitVec.max_def,ite_eq_left ?_]
    · rfl
    exact (bounds p .kernel).lower
  · contradiction
  · cases h
    rw [clip,sum p.layout.blob,BitVec.max_def,ite_eq_left ?_]
    · rfl
    exact (bounds p .dtb).lower
  contradiction

theorem active (p : Plan b) (mem : r ∈ (layoutFor b).regions)
    (h : classify r.tag = some k) : (Track.region b).start < r.start + r.size ↔ enabled b k := by
  have upper : r.start + r.size = (interval b k).hi :=
    congrArg Scan.Interval.hi (clipped p mem h)
  rw [upper]
  constructor
  · intro positive eq
    subst k
    exact positive
  intro use
  have ok := span p use
  exact Nat.lt_of_le_of_lt ok.lower ok.nonempty

theorem inactive (p : Plan b) (mem : r ∈ (layoutFor b).regions) (tag : r.tag = 1)
    (no : ¬enabled b .unknown) : r.start + r.size ≤ (Track.region b).start := by
  have eq : classify r.tag = some .unknown := by rw [tag]; rfl
  exact Nat.le_of_not_lt (fun lt => no ((active p mem eq).mp lt))

theorem usableActive (p : Plan b) (mem : r ∈ (layoutFor b).regions) (tag : r.tag = 8) :
    (Track.region b).start < r.start + r.size := by
  have usable := (p.layout.usable r mem tag).1.1
  have positive := ((Extrema.ofPartition p.layout.partition p.layout.top).entries r mem).1
  rw [BitVec.lt_def,endNat p mem]
  change (trackedStart b).toNat < r.stop
  rw [tracked p,Region.stop]
  exact Nat.lt_of_le_of_lt (Nat.le_trans (trackedBounds _).1 usable) (Nat.lt_add_of_pos_right positive)

end M0.Runtime.Metadata.Mark
