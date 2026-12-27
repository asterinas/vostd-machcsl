import M0.Runtime.Geometry.PoolBounds
import M0.Runtime.ProgramLayout
import Batteries.Tactic.OpenPrivate

/-! The physical ownership left at the frame metadata call suffices
for the next allocation. Only the low cursor has passed the AP pointer
table and all AP copies. The descriptors must fit in a single pool.
No contents of the fresh bytes are assumed. -/
namespace M0.Runtime
open MachCSL Iris Iris.BI M0.Allocator M0.Regions.Normalize Geometry

set_option maxHeartbeats 1600000
set_option maxRecDepth 32768

def descriptorCursor (b : BootConfig) : Cursor :=
  ⟨BitVec.ofNat 64 (metaStart b), Pools.lowEnd (layoutFor b)⟩

def highCursor (b : BootConfig) : Cursor :=
  ⟨Pools.highStart (layoutFor b),Pools.highEnd (layoutFor b)⟩

/-- Prefer the low suffix if it holds the entire descriptor array. -/
def selectedCursor (b : BootConfig) : Cursor :=
  if lowRoom b then descriptorCursor b else highCursor b

namespace Input

open private keepsToBlob from M0.Runtime.TailMemoryPool

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw)

def afterDescriptors : FreeRAM :=
  (i.tailPool.takeRows program.rows).takeRange (selectedCursor i.config).tail
    (FrameMeta.bytesFor i.config.ram)

def beforeCopies (pa : PAddr) (dt : File) := Tail.takeData (afterFind (onceRAM pa dt))

theorem gapFree (h : Suitable i.config) :
    (beforeCopies pa dt).allows (layoutFor i.config).main.start
      (layoutFor i.config).main.size.toNat = true := by
  have v := i.validLayout h
  have start : (layoutFor i.config).main.start = Tail.apPA := by
    exact BitVec.eq_of_toNat_eq (v.mainSize.1.trans (Tail.apStart _).symm)
  have e : (layoutFor i.config).main.stop = pa.toNat :=
    v.mainSize.2.2.trans (i.supported.valid.dtb_toNat.symm.trans (congrArg BitVec.toNat i.address))
  apply (keepsToBlob i).afterFind.takeData _ _ (Nat.le_of_eq e)
  rw [start]
  exact Tail.freeAP _

theorem initialCursor (h : Suitable i.config) :
    Cursor.Valid (beforeCopies pa dt) (initialFor (layoutFor i.config)) machine.ram :=
  (initialFor_valid (r := beforeCopies pa dt) (i.validLayout h) (i.gapFree h)).widen i.supported.bank

/-- The low pool stops at the DTB or 4 GiB after the AP
reservation and after every fetch window in the linked program. -/
theorem lowBefore (h : Suitable i.config) :
    Cursor.Valid (i.tailPool.takeRows program.rows) (descriptorCursor i.config) machine.ram := by
  have v := i.validLayout h
  have hb : i.config.Valid := i.supported.valid
  have hr := i.initialCursor h
  have hd := h.room hb
  obtain ⟨aligned,lo,hi⟩ := hd.descriptors v
  have dtTop : i.config.dtbStart < 2^64 := Nat.lt_trans v.blob (Nat.lt_trans v.after v.top)
  have lower : (descriptorCursor i.config).tail.toNat = metaStart i.config :=
    Nat.mod_eq_of_lt (by omega)
  have upper : (descriptorCursor i.config).limit.toNat = min i.config.dtbStart (2^32) :=
    Pools.lowEnd_eq (layoutFor i.config)
  have below : (descriptorCursor i.config).limit.toNat ≤
      (initialFor (layoutFor i.config)).limit.toNat :=
    Nat.le_trans (Nat.le_of_eq upper)
      (Nat.le_trans (Nat.min_le_left ..) (Nat.le_of_eq hb.dtb_toNat.symm))
  have ap := Tail.apEnd i.config
  have base : (initialFor (layoutFor i.config)).tail.toNat = Tail.apPA.toNat :=
    v.mainSize.1.trans (Tail.apStart _).symm
  refine ⟨Nat.le_trans i.supported.bank.1 (Nat.le_trans lo (Nat.le_of_eq lower.symm)),by omega,?_,by omega,?_,?_⟩
  · exact Nat.le_trans below hr.upper
  · rw [upper]
    have page : i.config.dtbStart % 4096 = 0 := v.dtbPage
    omega
  · intro p pLo pHi
    refine ⟨⟨hr.free _ (by omega) (Nat.lt_of_lt_of_le pHi below),Or.inr (by omega)⟩,?_⟩
    intro pc hpc
    have before := Nat.le_trans (of_decide_eq_true (List.all_eq_true.mp ProgramLayout.below pc hpc))
      Tail.above
    exact Or.inr (by omega)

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

/-- The high pool lies outside all instruction windows, the stack, global
words, the AP table, and the CPU-local copies. -/
theorem highBefore (h : Suitable i.config) (above : 2^32 < i.config.ram.limit) :
    Cursor.Valid (i.tailPool.takeRows program.rows) (highCursor i.config) machine.ram := by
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
  refine ⟨⟨i.outsideBlob outside free,Or.inr (by omega)⟩,?_⟩
  intro pc hpc
  have before := Nat.le_trans (of_decide_eq_true (List.all_eq_true.mp ProgramLayout.below pc hpc))
    Tail.above
  exact Or.inr (by omega)

/-- Falling back to the high pool implies that this is an active range.
The exact usable length comes from the larger of the two candidates. -/
theorem fallback (h : Suitable i.config) (need : ¬ lowRoom i.config) :
    2^32 ≤ (highCursor i.config).tail.toNat ∧
    2^32 < i.config.ram.limit ∧
    (highCursor i.config).tail.toNat + FrameMeta.bytesFor i.config.ram ≤
      (highCursor i.config).limit.toNat := by
  have hb : i.config.Valid := i.supported.valid
  have enough : highRoom i.config := (h.room hb).2.resolve_left need
  obtain ⟨range,size⟩ := Pools.range (i.validLayout h) h.prefer
  have fits := Nat.le_trans enough (Nat.le_of_eq size.symm)
  have positive : 0 < FrameMeta.bytesFor i.config.ram :=
    Nat.mul_pos (FrameMeta.countBounds hb).1 (by decide)
  rcases range with empty | active
  · rw [empty.2.1] at fits
    simp at fits
    omega
  refine ⟨active.1,Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt active.1 active.2.2.1)
    active.2.2.2.1,?_⟩
  change (Pools.highStart (layoutFor i.config)).toNat + FrameMeta.bytesFor i.config.ram ≤
    (Pools.highEnd (layoutFor i.config)).toNat
  omega

theorem descriptorValid (h : Suitable i.config) :
    Cursor.Valid (i.tailPool.takeRows program.rows) (selectedCursor i.config) machine.ram := by
  unfold selectedCursor
  split
  · exact i.lowBefore h
  · rename_i need
    exact i.highBefore h (i.fallback h need).2.1

theorem descriptorFits (h : Suitable i.config) :
    let c := selectedCursor i.config
    c.Fits c.tail (FrameMeta.bytesFor i.config.ram) := by
  have hb : i.config.Valid := i.supported.valid
  apply (i.descriptorValid h).fitsPages (FrameMeta.countBounds hb).1
  unfold selectedCursor
  split
  · rename_i low
    change (BitVec.ofNat 64 (metaStart i.config)).toNat + FrameMeta.bytesFor i.config.ram ≤
      (Pools.lowEnd (layoutFor i.config)).toNat
    rw [Pools.lowEnd_eq, BitVec.toNat_ofNat]
    exact Nat.le_trans (Nat.add_le_add_right (Nat.mod_le ..) _) low
  · rename_i need
    exact (i.fallback h need).2.2

theorem descriptorResidual (h : Suitable i.config) :
    let c := selectedCursor i.config
    let n := FrameMeta.bytesFor i.config.ram
    let r := i.tailPool.takeRows program.rows
    machine.ram.contains c.tail n ∧
      (c.advance c.tail n).tail.toNat = c.tail.toNat + n ∧
      Cursor.Valid (r.takeRange c.tail n) (c.advance c.tail n) machine.ram ∧
      ∀ p, c.tail.toNat ≤ p → p < c.tail.toNat + n → ¬(r.takeRange c.tail n).free p := by
  have v := i.descriptorValid h
  have fits := i.descriptorFits h
  exact ⟨v.inside fits,fits.noWrap,v.advance fits,Cursor.excluded _ _ _⟩

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

theorem takeDescriptors (h : Suitable i.config) (real : BootImage) :
    let a := (selectedCursor i.config).tail
    let n := FrameMeta.bytesFor i.config.ram
    let r := i.tailPool.takeRows program.rows
    real.pool r.free ⊢@{IProp GF}
      Early.block a n (fun j => real.byte (a.toNat + j)) ∗ real.pool (r.takeRange a n).free := by
  have v := i.descriptorValid h
  have fits := i.descriptorFits h
  refine real.pool_bytes curCtx _ _ _ (v.inside fits) ?_ (v.available fits) (fun _ hp => hp)
  intro j hj
  rw [(BootImage.ram_offset (v.inside fits) j hj).2]

end Input
end M0.Runtime
