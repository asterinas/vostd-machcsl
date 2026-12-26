import M0.Runtime.Geometry.Bounds

/-! Interpret the allocator descriptor in the report. The address of
each active high range lies in RAM, outside both reservations. The
low and high lengths maximize the respective parts of usable records. -/

namespace M0.Runtime
open MachCSL M0.Regions.Normalize Geometry

set_option maxHeartbeats 1600000
set_option maxRecDepth 32768

namespace Pools

def highBytes (x : Region) := x.stop - max x.start.toNat (2^32)

/-- An empty high range uses the Rust sentinel 0..0. A nonempty one
is disjoint from the low pool, kernel image and rounded DTB. -/
def HighRange (l : RegionLayout) (a z : PAddr) : Prop :=
  (a = 0 ∧ z = 0 ∧ l.ram.limit ≤ 2^32) ∨
  (2^32 ≤ a.toNat ∧ l.kernelEnd ≤ a.toNat ∧ a.toNat < z.toNat ∧
   z.toNat ≤ l.ram.limit ∧ a.toNat % 4096 = 0 ∧ z.toNat % 4096 = 0 ∧
   (z.toNat ≤ l.dtbStart ∨ l.dtbEnd ≤ a.toNat))

variable {l : RegionLayout}

theorem range (v : l.Valid) (p : Prefer l) :
    HighRange l (highStart l) (highEnd l) ∧
    (highEnd l).toNat - (highStart l).toNat = max (middleBytes l) (lastBytes l) := by
  have kernel := p.1
  have blob := v.blob
  have last := v.after
  have top := v.top
  have endOk : l.dtbStart < 2^64 := by omega
  have startOk : lastBase l < 2^64 := by unfold lastBase; omega
  have page : lastBase l % 4096 = 0 := by
    have := v.blobPage
    unfold lastBase
    omega
  unfold HighRange highStart highEnd
  by_cases take : middleBytes l < lastBytes l
  · rw [ite_eq_left take,ite_eq_left take,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt startOk,Nat.mod_eq_of_lt top,Nat.max_eq_right (Nat.le_of_lt take)]
    have pos : lastBase l < l.ram.limit := by unfold lastBytes at take; omega
    have cut : 2^32 ≤ lastBase l := Nat.le_max_right ..
    exact ⟨.inr ⟨cut,Nat.le_trans (Nat.le_of_lt kernel) cut,pos,Nat.le_refl _,page,v.topPage,
      .inr (Nat.le_max_left ..)⟩,rfl⟩
  rw [ite_eq_right take,ite_eq_right take,Nat.max_eq_left (Nat.le_of_not_lt take)]
  by_cases used : 2^32 < l.dtbStart
  · rw [ite_eq_left used,ite_eq_left used,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show 2^32 < 2^64 by decide),Nat.mod_eq_of_lt endOk]
    exact ⟨.inr ⟨Nat.le_refl _,(Nat.le_of_lt kernel),used,(Nat.le_of_lt (Nat.lt_trans blob last)),
      by decide,v.dtbPage,.inl (Nat.le_refl _)⟩,rfl⟩
  rw [ite_eq_right used,ite_eq_right used]
  unfold middleBytes lastBytes lastBase at take
  exact ⟨.inl ⟨rfl,rfl,by omega⟩,(Nat.sub_eq_zero_of_le (Nat.le_of_not_lt used)).symm⟩

theorem largest (v : l.Valid) (p : Prefer l) (x : Region) (mem : x ∈ l.regions)
    (usable : x.tag = 8) :
    lowBytes x ≤ (lowEnd l).toNat - l.main.start.toNat ∧
    highBytes x ≤ (highEnd l).toNat - (highStart l).toNat := by
  rw [lowEnd_eq, ← v.mainSize.2.2, (range v p).2]
  refine ⟨p.largest v x mem usable,?_⟩
  simp only [RegionLayout.regions,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
  · exact absurd usable (by simp [span])
  · have := v.kernel
    have := p.1
    rw [highBytes,(span_eq v.before (by omega) 8).2.2]
    omega
  · exact absurd usable (by simp [span])
  · rw [highBytes,v.mainSize.1,v.mainSize.2.2,Nat.max_eq_right (Nat.le_of_lt p.1)]
    exact Nat.le_max_left ..
  · exact absurd usable (by simp [span])
  · have h := span_eq v.after v.top 8
    rw [highBytes,h.1,h.2.2]
    exact Nat.le_max_right ..

end Pools

/-- Read the two physical ranges and the still unused high cursor
directly from the memory at the formatting call. -/
theorem Report.pools {b : BootConfig} {s : Early.State} (h : Report b s) (ok : Suitable b) :
    let l := layoutFor b
    ∃ lowLimit a z : PAddr,
      Report.Word s.mem (Report.alloc + 0x18) 8 lowLimit ∧
      Report.Word s.mem (Report.alloc + 0x20) 8 a ∧
      Report.Word s.mem (Report.alloc + 0x28) 8 z ∧
      Report.Word s.mem (Report.alloc + 0x38) 8 a ∧
      lowLimit.toNat = min b.dtbStart (2^32) ∧ Pools.HighRange l a z ∧
      ∀ x ∈ l.regions, x.tag = 8 →
        lowBytes x ≤ lowLimit.toNat - l.main.start.toNat ∧ Pools.highBytes x ≤ z.toNat - a.toNat := by
  obtain ⟨_,_,_,lo,a,z,_,cursor⟩ := h.allocator
  exact ⟨_,_,_,lo,a,z,cursor,Pools.lowEnd_eq _,(Pools.range h.layout ok.prefer).1,
    Pools.largest h.layout ok.prefer⟩

end M0.Runtime
