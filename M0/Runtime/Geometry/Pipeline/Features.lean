import M0.Runtime.Geometry.Pipeline.Publish
import M0.DeviceTree.ISA.FeatureState
import M0.DeviceTree.ISA.IsaBegin
import M0.DeviceTree.ISA.IsaExit
import M0.Runtime.Reloc.GlobalsFrame

/-! Use the normal ISA probe certificate without assuming a particular
number of memory regions. The lock, logger and published table survive
the entire probe, including its prologue and epilogue. -/

variable {allowHigh : Bool}

namespace M0.Runtime.Geometry.Pipeline
open MachCSL LeanRV64D M0.Bare M0.Mapped M0.Early M0.Regions.Normalize
open M0.Runtime.Geometry.Normalize M0.FrameMeta

set_option maxHeartbeats 3200000
set_option maxRecDepth 65536

open M0.Runtime.Reloc M0.Runtime.View M0.Rust.PostFdt

variable {rs : List Region} {top : Nat} {b : BootConfig} {s x : State}
  {m : Memory} {vs : Bytes}

/-- All data required to call the allocator, before lock acquisition. -/
structure AtCall (b : BootConfig) (rs : List Region) (top : Nat) (s : State) (vs : Bytes) : Prop where
  space : Allocation.Space b s.mem
  stack : s.regs.get 2 = KernelInit.linked.second
  gp : bootGP s.regs
  lock : Report.Word s.mem Report.alloc 4 0
  level : Report.Word s.mem Logger.logPA 1 0
  status : Report.Word s.mem earlyPA 4 2
  table : Publication rs top s.mem vs

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat} {img : Image} {n : Nat}
  {i : M0.Runtime.Input machine dt pa fw}

/-- Pre-existing boot memory, independent of the values and number
of the input rows. No allocator descriptor is assumed initialized. -/
structure Boot (i : M0.Runtime.Input machine dt pa fw) (img : Image) (m : Memory) : Prop where
  space : Allocation.Space i.config m
  layout : m.map area = (i.commonStart img).mem.map area
  dtb : Discover.Published img pa dt m
  lock : Report.Word m Report.alloc 4 0
  level : Report.Word m Logger.logPA 1 0
  isa : Report.Word m KernelInit.Isa.flagPA 4 0

omit platform in
private theorem Publication.afterProbe (h : Input rs top) (pub : Publication rs top m vs)
    {l : Memory} (sep : View.separated l) (pres : Feature.Preserved m l) :
    Publication rs top l vs := by
  have has : hasSpan l (Metadata.table vs) :=
    Discover.asSpan (pres (Discover.asWord pub.sep pub.has)
      (by change Feature.Stable Report.info 0x3040; decide +kernel))
  exact ⟨sep,has,(Metadata.publishedTable_iff sep has h.capacity).mpr (h.published pub)⟩

theorem Input.features (h : Input rs top) (suitable : Geometry.Suitable i.config allowHigh)
    (ok : i.tailOK img = true) (mapped : pa.toNat + dt.size ≤ 2^39)
    {masks : Feature.Masks} (probe : Feature.Verified img dt n masks)
    (env : Boot i img m) (stack : View.available m Geometry.Normalize.high)
    (out : Output rs top m s vs) :
    ∃ t, program.run i.config.ram KA.extensionInit s (2+n+9) = some (Allocator.callPC,t) ∧
      AtCall i.config rs top t vs := by
  have p := i.plan suitable
  have d := out.returned
  have space := env.space.transport d.shape
  have shape := d.shape.trans env.layout
  have pub := Globals.preserved env.dtb env.space.sep (Reserve.top ok) d.keep
  have avail : View.available s.mem Geometry.Normalize.high := by
    unfold View.available; rw [d.shape]; exact stack
  obtain ⟨u,first,beg⟩ := IsaBegin.fromRegisters p space d.stack d.link d.gp pub.flag
    (Allocation.hasInside avail (by unfold Interval.inside; decide +kernel))
    (Allocation.hasInside avail (by unfold Interval.inside; decide +kernel))
  have level := d.keep env.level (by decide +kernel)
  obtain ⟨v,run,loop⟩ := Feature.executeIn suitable ok mapped space shape pub level beg probe
  have sh := (Allocation.runShape run).trans beg.shape
  have flag := d.keep env.isa (by decide +kernel)
  have src : IsaExit.Source i.config v := by
    refine ⟨space.transport sh,?_,loop.sp,loop.gp,
      Feature.beforeExit beg loop level (by decide +kernel),
      Feature.beforeExit beg loop flag (by decide +kernel),
      loop.keep beg.saved (by decide +kernel)⟩
    unfold View.available; rw [sh]; exact avail
  obtain ⟨t,last,done⟩ := IsaExit.run p src
  have keep : Feature.Preserved s.mem t.mem := Feature.preserved beg loop done
  refine ⟨t,Allocation.transfer (Allocation.transfer first run) last,done.space,done.sp,done.gp,
    keep (d.keep env.lock ?_) ?_,keep level ?_,keep d.status ?_,
    out.pub.afterProbe h done.space.sep keep⟩
  all_goals decide +kernel

end M0.Runtime.Geometry.Pipeline
