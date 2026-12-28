import M0.Runtime.Allocation.Before
import M0.Runtime.Metadata.Inputs

/-! The fields inspected by the frame metadata scan survive AP setup.
The span assumptions are exactly the physical layout used by the caller.
The serial lock is still 2 here, before the log writer acquires it. -/

namespace M0.Runtime.Allocation
open MachCSL LeanRV64D M0.Early M0.Runtime.Report M0.Rust.PostFdt

set_option maxHeartbeats 2200000
set_option maxRecDepth 16384

structure Fixed (b : BootConfig) (m : Memory) : Prop where
  base : Word m globalPA 8 (Rust.linearVA b.dtb)
  len : Word m (globalPA+8) 8 b.blobBytes
  tree : Word m oncePA 4 2
  early : Word m earlyPA 4 2
  isa : Word m (KA.highPA KA.isaExtensions + 16) 4 2
  log : Word m (KA.highPA KA.logState) 8 2
  serial : Word m Rust.serialPA 4 2
  level : Word m Logger.logPA 1 8
  custom : Word m (Logger.logPA + 24) 1 0

/-- The metadata reader needs no preservation of either allocator
cursor. This common part of both AP postconditions is sufficient. -/
def metaStable (a : PAddr) (n : Nat) := Stable a n ∧ apart (Report.alloc+0x38) 8 a n

instance (a : PAddr) (n : Nat) : Decidable (metaStable a n) := by
  unfold metaStable
  infer_instance

structure MetadataFrame (m t : Memory) : Prop where
  shape : t.map View.area = m.map View.area
  keep : ∀ {a n v}, Word m a n v → metaStable a n → Word t a n v

variable {b : BootConfig} {m t : Memory} {s : State}

theorem MetadataFrame.fixed (h : MetadataFrame m t) (f : Fixed b m) : Fixed b t := by
  refine ⟨h.keep f.base ?_,h.keep f.len ?_,h.keep f.tree ?_,h.keep f.early ?_,
    h.keep f.isa ?_,h.keep f.log ?_,h.keep f.serial ?_,h.keep f.level ?_,h.keep f.custom ?_⟩
  all_goals decide +kernel

theorem MetadataFrame.regions (h : MetadataFrame m t) (rs : Report.Regions b m) :
    Report.Regions b t := by
  have ok : ∀ i : Fin 6, let a := Report.info + 0x38 + BitVec.ofNat 64 (24 * i.val)
      metaStable a 8 ∧ metaStable (a+8) 8 ∧ metaStable (a+16) 1 := by decide +kernel
  refine ⟨h.keep rs.1 (by decide +kernel),fun i => ?_⟩
  obtain ⟨start,size,tag⟩ := rs.2 i
  obtain ⟨a,c,d⟩ := ok i
  exact ⟨h.keep start a,h.keep size c,h.keep tag d⟩

theorem Space.contiguous (h : Space b m) : View.available m ⟨Report.info.toNat,0x3040⟩ := by
  obtain ⟨d,mem,inc⟩ := h.after
  refine ⟨d,mem,View.Interval.trans ?_ inc⟩
  unfold View.Interval.inside
  decide +kernel

theorem MetadataFrame.source (h : MetadataFrame m t) (mem : Space b m)
    (f : Fixed b m) (rs : Report.Regions b m) : Metadata.Source b t := by
  have space := mem.transport h.shape
  have fixed := h.fixed f
  exact ⟨space.sep,space.low,space.high,space.contiguous,fixed.early,fixed.level,
    fixed.custom,fixed.serial,h.regions rs⟩

theorem AtMeta.frame (h : AtMeta b m s) : MetadataFrame m s.mem :=
  ⟨h.shape,fun word safe => h.keep word safe.1⟩

theorem AtMeta.fixed (h : AtMeta b m s) (f : Fixed b m) : Fixed b s.mem :=
  h.frame.fixed f

theorem AtMeta.source (h : AtMeta b m s) (mem : Space b m)
    (f : Fixed b m) (rs : Report.Regions b m) : Metadata.Source b s.mem :=
  h.frame.source mem f rs

end M0.Runtime.Allocation
