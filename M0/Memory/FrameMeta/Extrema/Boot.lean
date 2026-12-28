import M0.Memory.FrameMeta.Extrema.Table

/-! Instantiate the variable-length table proof from an actual boot
report. The current producer places one masked and one tracked record
before the suffix. Other producers may use Extrema.published directly. -/
namespace M0.FrameMeta.Extrema
open MachCSL M0.Early M0.Mapped M0.Regions.Normalize M0.Runtime Iris

def seed (l : RegionLayout) := [span 0 l.ram.base 1,span l.ram.base l.kernelStart 8]
def remaining (l : RegionLayout) := [span l.kernelStart l.kernelEnd 4,l.main,
  span l.dtbStart l.dtbEnd 5,span l.dtbEnd l.ram.limit 8]

structure Published (l : RegionLayout) (m : Memory) : Prop where
  table : Table l.regions
  bounds : Bounds l.ram.base l.kernelStart (remaining l)
  rows : Rows Allocation.imageBank m (cursor (seed l).length) (remaining l)
  top : upper l.kernelStart (remaining l) = l.ram.limit
  count : Report.Word m (Report.info + 0x3038) 8 (BitVec.ofNat 64 l.regions.length)

variable {l : RegionLayout} {b : BootConfig} {s : Early.State}

theorem fromReport (h : Report b s) : Published (layoutFor b) s.mem := by
  let l := layoutFor b
  have v : l.Valid := h.layout
  have top := v.top
  have ht := v.after
  have dt := v.blob
  have gap := v.gap
  have kernel := v.kernel
  have tail : Partition l.kernelStart l.ram.limit (remaining l) := by
    have rest := v.partition.2.2.2.2.2.2.2.2
    rw [(span_eq v.before (by omega) 8).2.2] at rest
    exact rest
  have bound : Bounds l.ram.base l.kernelStart (remaining l) :=
    ⟨v.before,by omega,fun x mem => (tail.bounds.2 x mem).1,ofPartition tail v.top⟩
  have hv : Metadata.PublishedTable s.mem (seed l ++ remaining l) := h.regions
  refine ⟨ofPartition h.layout.partition h.layout.top,bound,
    suffix (show (seed l ++ remaining l).length ≤ Metadata.capacity from show 6 ≤ 512 by decide)
      hv,?_,h.regions.1⟩
  change (span l.dtbEnd l.ram.limit 8).stop = l.ram.limit
  exact (span_eq ht top 8).2.2

/-- Apply either linked loop to the same table and memory observed by
the boot proof. The loop register file and hart belong to the caller. -/
theorem Published.contractValid [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {m : Memory} (data : Published l m)
    (a : Pass) (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c)
    (within : Allocation.imageBank.Within machine.ram) {r : RegMap}
    (live : Live a r (cursor (seed l).length) (limit (cursor (seed l).length) (remaining l))
      l.ram.base l.kernelStart) :
    (contract (GF := GF) cpu a a.code (cursor (seed l).length) l.ram.base l.kernelStart
      (remaining l) r m).Valid phys (T cpu) cpu c :=
  valid (linked a) cpu hc within data.bounds (by simp [remaining])
    (cursorRange (show (seed l).length + (remaining l).length ≤ Metadata.capacity from
      show 6 ≤ 512 by decide)) data.rows live

end M0.FrameMeta.Extrema
