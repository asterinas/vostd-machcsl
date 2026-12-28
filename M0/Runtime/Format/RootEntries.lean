import M0.Runtime.Format.Progress
import M0.Runtime.Metadata.Borrow.Walk.Child

/-! Recover both empty runs in the root and the 510 empty entries
before the high mapping in its Sv48 child. The pointer at child index
510 remains in the shared translation resources. -/
namespace M0.Runtime.Input
open MachCSL M0.Early M0.Mapped Iris Iris.BI Iris.ProofMode Metadata
open Metadata.Borrow.Skip (base rootClear secondBase secondCount clearRange)
open Rust.PostFdt (words)
open Metadata.Borrow.Walk (childCount)

set_option maxRecDepth 65536
set_option maxHeartbeats 4800000

def tablesClear (img : Image) := rootClear img && clearRange img KA.bootL3 childCount

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw)

private theorem rangeFree {img : Image} (geo : Geometry.Suitable i.config)
    (code : Parser img) (fits : img.fits i.config = true) (a : PAddr) (n : Nat)
    (low : a.toNat + n ≤ Bss.startPA.toNat + Bss.size := by decide +kernel)
    (ok : tailStatic.allows a n = true := by decide +kernel)
    (unused : avoids (pcs Format.Console.program.rows) 4 a n = true := by decide +kernel)
    (before : a.toNat + n ≤ Tail.apPA.toNat := by decide +kernel) :
    available i.descriptorPool.free a n := by
  have free := i.tailPool.sound (i.tailKeeps code fits a n low ok)
  exact (free.after_rows unused).after_range
    (.inr (Nat.le_trans before (Descriptor.above (i.plan geo))))

theorem prefixFree {img : Image} (geo : Geometry.Suitable i.config)
    (code : Parser img) (fits : img.fits i.config = true) :
    available i.descriptorPool.free base (8*Borrow.Skip.count) :=
  i.rangeFree geo code fits base (8*Borrow.Skip.count)

theorem suffixFree {img : Image} (geo : Geometry.Suitable i.config)
    (code : Parser img) (fits : img.fits i.config = true) :
    available i.descriptorPool.free secondBase (8*secondCount) :=
  i.rangeFree geo code fits secondBase (8*secondCount)

theorem childFree {img : Image} (geo : Geometry.Suitable i.config)
    (code : Parser img) (fits : img.fits i.config = true) :
    available i.descriptorPool.free KA.bootL3 (8*childCount) :=
  i.rangeFree geo code fits KA.bootL3 (8*childCount)

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def scanPool (real : BootImage) : IProp GF :=
  if Descriptor.covered i.config then
    iprop(words base Borrow.Skip.count Borrow.Skip.empty ∗
      words secondBase secondCount Borrow.Skip.empty ∗
      words KA.bootL3 childCount Borrow.Skip.empty ∗
      real.pool (((i.descriptorPool.takeRange base (8*Borrow.Skip.count)).takeRange
        secondBase (8*secondCount)).takeRange KA.bootL3 (8*childCount)).free)
  else real.pool i.descriptorPool.free

private theorem claimEmpty {img : Image} {real : BootImage} {a : PAddr} {n : Nat}
    (pool : FreeRAM) (loaded : img.Loaded real) (clear : clearRange img a n = true)
    (free : available pool.free a (8*n)) (ram : inRam a (8*n)) :
    real.pool pool.free ⊢@{IProp GF} words a n Borrow.Skip.empty ∗
      real.pool (pool.takeRange a (8*n)).free := by
  obtain ⟨layout,zeros⟩ := Bool.and_eq_true_iff.mp clear
  have own := real.pool_bytes (GF := GF) (keep := (pool.takeRange a (8*n)).free)
    curCtx a (fun _ => 0) (8*n) ram (by
      intro j hj
      rw [(BootImage.ram_offset ram j hj).2,loaded.data layout _ (by omega) (by omega)]
      exact eq_of_beq (List.all_eq_true.mp zeros j (List.mem_range.mpr hj)))
    free (fun _ h => h)
  exact own.trans (sep_mono (zero_words a n) .rfl)

theorem rootEntries [BootWindow] {img : Image} {real : BootImage}
    (geo : Geometry.Suitable i.config) (code : Parser img) (fits : img.fits i.config = true)
    (loaded : img.Loaded real) (clear : tablesClear img = true) :
    real.pool i.descriptorPool.free ⊢@{IProp GF} i.scanPool real := by
  unfold scanPool
  split
  · obtain ⟨root,child⟩ := Bool.and_eq_true_iff.mp clear
    obtain ⟨first,second⟩ := Bool.and_eq_true_iff.mp root
    have left := claimEmpty (GF := GF) i.descriptorPool loaded first
      (i.prefixFree geo code fits) (BootWindow.ram (by decide +kernel))
    have right := claimEmpty (GF := GF) (i.descriptorPool.takeRange base (8*Borrow.Skip.count))
      loaded second ((i.suffixFree geo code fits).after_range (by decide +kernel))
      (BootWindow.ram (by decide +kernel))
    have childWords := claimEmpty (GF := GF) ((i.descriptorPool.takeRange base
      (8*Borrow.Skip.count)).takeRange secondBase (8*secondCount)) loaded child
      (((i.childFree geo code fits).after_range (by decide +kernel)).after_range
        (by decide +kernel)) (BootWindow.ram (by decide +kernel))
    exact left.trans (sep_mono .rfl (right.trans (sep_mono .rfl childWords)))
  exact .rfl

end M0.Runtime.Input
