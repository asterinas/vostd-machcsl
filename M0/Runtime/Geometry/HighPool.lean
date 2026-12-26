import M0.Runtime.Geometry.Allocation
import M0.Runtime.Geometry.PoolBounds

/-! Ownership of the selected high pool at the formatting call.
Even after setting aside the frame descriptors, every page in the
nonempty high range can be separated from the remaining boot image. -/

namespace M0.Runtime
open MachCSL Iris Iris.BI Iris.ProofMode M0.Allocator M0.Regions.Normalize Geometry

set_option maxHeartbeats 1800000
set_option maxRecDepth 32768

def highCursor (b : BootConfig) : Cursor :=
  ⟨Pools.highStart (layoutFor b),Pools.highEnd (layoutFor b)⟩

namespace Input

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw)

def afterDescriptors : FreeRAM :=
  (i.tailPool.takeRows program.rows).takeRange (descriptorCursor i.config).tail
    (FrameMeta.bytesFor i.config.ram)

include i in
/-- Add both pieces of the DTB to the static reservations. This works
on either side of the file, including the trailing high interval. -/
private theorem outsideBlob {p : Nat} (outside : p < pa.toNat ∨ pa.toNat + dt.size ≤ p)
    (free : tailStatic.free p) : (beforeCopies pa dt).free p := by
  have top : i.config.ram.contains i.config.dtb dt.size := i.supported.valid.reserved.2.2
  rw [i.address] at top
  have endOk := Nat.lt_of_le_of_lt top.2 i.supported.valid.top
  have header : 40 ≤ dt.size := i.supported.valid.header
  have rest : (pa + 40).toNat = pa.toNat + 40 := by simp; omega
  have keep : parserRAM.takeSbi.takeParser.free p → (onceRAM pa dt).free p :=
    fun h => ⟨⟨h,by omega⟩,by omega⟩
  simp only [beforeCopies, tailStatic, Tail.takeData, afterFind, afterCall, FreeRAM.takePostFdt,
    FreeRAM.takeRows, FreeRAM.takeSlots, FreeRAM.takeRange, afterRows, afterRange, afterSlots] at free ⊢
  grind only

/-- The real free-memory predicate also excludes all instruction windows,
stack and global words, the AP table, copies and descriptor reservation. -/
theorem highValid (h : Suitable i.config) (above : 2^32 < i.config.ram.limit) :
    Cursor.Valid i.afterDescriptors (highCursor i.config) machine.ram := by
  have range := (Pools.range (i.validLayout h) h.prefer).1
  rcases range with empty | ⟨high,_,ordered,top,startPage,endPage,apart⟩
  · exact absurd empty.2.2 (Nat.not_le_of_gt above)
  have space := (h.room i.supported.valid).low
  have base : i.config.ram.base < 2^32 :=
    Nat.lt_trans h.before (show imageStart < 2^32 by decide +kernel)
  refine ⟨Nat.le_trans i.supported.bank.1 (Nat.le_trans (Nat.le_of_lt base) high),
    Nat.le_of_lt ordered,Nat.le_trans top i.supported.bank.2,startPage,endPage,?_⟩
  intro p lo hi
  change (Pools.highStart (layoutFor i.config)).toNat ≤ p at lo
  change p < (Pools.highEnd (layoutFor i.config)).toNat at hi
  have low := Nat.le_trans high lo
  have ap := Tail.apEnd i.config
  have addr : i.config.dtbStart = pa.toNat :=
    i.supported.valid.dtb_toNat.symm.trans (congrArg BitVec.toNat i.address)
  have dtEnd : pa.toNat + dt.size ≤ (layoutFor i.config).dtbEnd := by
    change pa.toNat + dt.size ≤ i.config.dtbStart + RegionLayout.pageBytes dt.size
    unfold RegionLayout.pageBytes
    omega
  have outside : p < pa.toNat ∨ pa.toNat + dt.size ≤ p := by
    rcases apart with before | after
    · exact Or.inl (Nat.lt_of_lt_of_le hi (Nat.le_trans before (Nat.le_of_eq addr)))
    · exact Or.inr (Nat.le_trans dtEnd (Nat.le_trans after lo))
  have free := tailStatic.sound (Tail.freeAP (p+1)) p (by omega) (by omega)
  have cursor : (descriptorCursor i.config).tail.toNat ≤ metaStart i.config :=
    Nat.mod_le _ _
  refine ⟨⟨⟨i.outsideBlob outside free,Or.inr (by omega)⟩,?_⟩,Or.inr (by omega)⟩
  intro pc hpc
  have before := Nat.le_trans (of_decide_eq_true (List.all_eq_true.mp ProgramLayout.below pc hpc))
    Tail.above
  exact Or.inr (by omega)

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

/-- Simultaneously separate the bytes for metadata and a fitting high
request. This is a resource lemma, independent of the next allocator call. -/
theorem takeHigh (h : Suitable i.config)
    {a : PAddr} {n : Nat} (fits : (highCursor i.config).Fits a n) (real : BootImage) :
    let d := (descriptorCursor i.config).tail
    real.pool (i.tailPool.takeRows program.rows).free ⊢@{IProp GF}
      Early.block d (FrameMeta.bytesFor i.config.ram) (fun j => real.byte (d.toNat + j)) ∗
      Early.block a n (fun j => real.byte (a.toNat + j)) ∗
      real.pool (i.afterDescriptors.takeRange a n).free := by
  have above : 2^32 < i.config.ram.limit := by
    rcases (Pools.range (i.validLayout h) h.prefer).1 with empty | active
    · have bound : a.toNat + n ≤ (Pools.highEnd (layoutFor i.config)).toNat := fits.2.2.2.2
      rw [empty.2.1] at bound
      have pos := fits.2.2.1
      simp at bound
      omega
    · exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt active.1 active.2.2.1) active.2.2.2.1
  have v := i.highValid h above
  have take : real.pool i.afterDescriptors.free ⊢@{IProp GF}
      Early.block a n (fun j => real.byte (a.toNat + j)) ∗
      real.pool (i.afterDescriptors.takeRange a n).free := by
    refine real.pool_bytes curCtx a _ n (v.inside fits) ?_ (v.available fits) (fun _ hp => hp)
    intro j hj
    rw [(BootImage.ram_offset (v.inside fits) j hj).2]
  have desc := i.takeDescriptors (GF := GF) h real
  dsimp only at desc ⊢
  unfold afterDescriptors at take ⊢
  iintro H
  icases desc $$ H with ⟨Hd, H⟩
  iframe Hd
  iapply take $$ H

end Input
end M0.Runtime
