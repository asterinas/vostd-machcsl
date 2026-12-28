import M0.Runtime.Format.Progress
import M0.Runtime.Metadata.Borrow.Skip.Empty

/-! Recover the live words between the identity and linear mappings
from the untouched part of the initial image. -/
namespace M0.Runtime.Input
open MachCSL M0.Early M0.Mapped Iris Iris.BI Iris.ProofMode Metadata
open Metadata.Borrow.Skip (base rootClear)
open Rust.PostFdt (words)

set_option maxRecDepth 65536
set_option maxHeartbeats 4800000

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw)

omit platform in
private theorem unused : avoids (pcs Format.Console.program.rows) 4 base (8*Borrow.Skip.count) = true := by
  decide +kernel

theorem prefixFree {img : Image} (geo : Geometry.Suitable i.config)
    (code : Parser img) (fits : img.fits i.config = true) :
    available i.descriptorPool.free base (8*Borrow.Skip.count) := by
  have free := i.tailPool.sound (i.tailKeeps code fits base (8*Borrow.Skip.count) (by decide +kernel)
    (by decide +kernel))
  exact (free.after_rows unused).after_range
    (.inr (Nat.le_trans (by decide +kernel) (Descriptor.above (i.plan geo))))

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def scanPool (real : BootImage) : IProp GF :=
  if Descriptor.covered i.config then
    iprop(words base Borrow.Skip.count Borrow.Skip.empty ∗ real.pool (i.descriptorPool.takeRange base (8*Borrow.Skip.count)).free)
  else real.pool i.descriptorPool.free

theorem rootEntries [BootWindow] {img : Image} {real : BootImage}
    (geo : Geometry.Suitable i.config) (code : Parser img) (fits : img.fits i.config = true)
    (loaded : img.Loaded real) (clear : rootClear img = true) :
    real.pool i.descriptorPool.free ⊢@{IProp GF} i.scanPool real := by
  unfold scanPool
  split
  · obtain ⟨layout,zeros⟩ := Bool.and_eq_true_iff.mp clear
    have ram : inRam base (8*Borrow.Skip.count) := BootWindow.ram (by decide +kernel)
    have own := real.pool_bytes (GF := GF)
      (keep := (i.descriptorPool.takeRange base (8*Borrow.Skip.count)).free)
      curCtx base (fun _ => 0) (8*Borrow.Skip.count) ram (by
        intro j hj
        rw [(BootImage.ram_offset ram j hj).2,loaded.data layout _ (by omega) (by omega)]
        exact eq_of_beq (List.all_eq_true.mp zeros j (List.mem_range.mpr hj)))
      (i.prefixFree geo code fits) (fun _ h => h)
    exact own.trans (sep_mono (zero_words base Borrow.Skip.count) .rfl)
  exact .rfl

end M0.Runtime.Input
