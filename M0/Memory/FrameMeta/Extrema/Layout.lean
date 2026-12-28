import M0.Memory.FrameMeta.Extrema.Count

/-! Pure properties of the boot producer's layout, shared by execution
and the post-boot table contract. -/
namespace M0.FrameMeta.Extrema
open MachCSL M0.Mapped M0.Early M0.Regions.Normalize M0.Runtime

def ignored (l : RegionLayout) := [span 0 l.ram.base 1]
def initial (l : RegionLayout) := span l.ram.base l.kernelStart 8
def seed (l : RegionLayout) := ignored l ++ [initial l]
def remaining (l : RegionLayout) := [span l.kernelStart l.kernelEnd 4,l.main,
  span l.dtbStart l.dtbEnd 5,span l.dtbEnd l.ram.limit 8]

variable {l : RegionLayout}

theorem initial_eq (v : l.Valid) :
    (initial l).start.toNat = l.ram.base ∧ (initial l).stop = l.kernelStart := by
  have h := span_eq v.before
    (Nat.lt_trans v.kernel (Nat.lt_trans v.gap (Nat.lt_trans v.blob (Nat.lt_trans v.after v.top)))) 8
  exact ⟨h.1,h.2.2⟩

theorem layoutBounds (v : l.Valid) : Bounds l.ram.base l.kernelStart (remaining l) := by
  have tail : Partition l.kernelStart l.ram.limit (remaining l) := by
    have rest := v.partition.2.2.2.2.2.2.2.2
    change Partition (initial l).stop _ _ at rest
    rw [(initial_eq v).2] at rest
    exact rest
  exact ⟨v.before,Nat.lt_of_le_of_lt tail.bounds.1 v.top,
    fun x mem => (tail.bounds.2 x mem).1,ofPartition tail v.top⟩

theorem layoutTop (v : l.Valid) : upper l.kernelStart (remaining l) = l.ram.limit :=
  (span_eq v.after v.top 8).2.2

def bootPath (l : RegionLayout) := path (ignored l) (initial l) (remaining l)

/-- The producer's instance of the generic scan, starting before both length checks. -/
theorem bootScan (v : l.Valid) {r : RegMap} {m : Memory} {bank : RamBank}
    (base : r.get 8 = KA.earlyInfo) (size : r.get 11 = BitVec.ofNat 64 l.regions.length)
    (rows : Rows bank m (cursor 0) l.regions) :
    ∃ q, q.get 10 = BitVec.ofNat 64 l.ram.base ∧ q.get 18 = BitVec.ofNat 64 l.ram.limit ∧
      M0.Early.run guardPC ⟨r,m⟩ (guardSites ++ bootPath l) bank = some (Pass.high.finish,⟨q,m⟩) := by
  have h := initial_eq v
  have bounds := layoutBounds v
  rw [← h.1,← h.2] at bounds
  have skip : ∀ y ∈ ignored l, tracked y.tag = false := by
    intro y hy
    obtain rfl := List.mem_singleton.mp hy
    rfl
  obtain ⟨q,lo,hi,run⟩ := counted (head := ignored l) (x := initial l) (xs := remaining l)
    base size skip rfl (show 6 ≤ 512 by decide) rows bounds
  rw [h.2,layoutTop v] at hi
  exact ⟨q,lo,hi,run⟩

end M0.FrameMeta.Extrema
