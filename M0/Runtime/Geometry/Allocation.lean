import M0.Runtime.Geometry.Bounds
import M0.Runtime.ProgramLayout
import Batteries.Tactic.OpenPrivate

/-! The physical ownership left at the frame metadata call suffices
for the next allocation. The cursor has passed the AP pointer table
and all AP copies. No contents of the fresh bytes are assumed. -/
namespace M0.Runtime
open MachCSL Iris Iris.BI M0.Allocator M0.Regions.Normalize Geometry

set_option maxHeartbeats 1600000
set_option maxRecDepth 32768

def descriptorCursor (b : BootConfig) : Cursor :=
  ⟨BitVec.ofNat 64 (metaStart b), Pools.lowEnd (layoutFor b)⟩

namespace Input

open private keepsToBlob from M0.Runtime.TailMemoryPool

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw)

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
theorem descriptorValid (h : Suitable i.config) :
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

theorem descriptorFits (h : Suitable i.config) :
    let c := descriptorCursor i.config
    c.Fits c.tail (FrameMeta.bytesFor i.config.ram) := by
  have hb : i.config.Valid := i.supported.valid
  have hd := h.room hb
  apply (i.descriptorValid h).fitsPages (FrameMeta.countBounds hb).1
  change (BitVec.ofNat 64 (metaStart i.config)).toNat + FrameMeta.bytesFor i.config.ram ≤
    (Pools.lowEnd (layoutFor i.config)).toNat
  rw [Pools.lowEnd_eq, BitVec.toNat_ofNat]
  exact Nat.le_trans (Nat.add_le_add_right (Nat.mod_le ..) _) hd

theorem descriptorResidual (h : Suitable i.config) :
    let c := descriptorCursor i.config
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
    let a := (descriptorCursor i.config).tail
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
