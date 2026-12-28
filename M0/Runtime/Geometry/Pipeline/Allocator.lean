import M0.Runtime.Geometry.Pipeline.Proof
import M0.Runtime.Metadata.Table

/-! The allocator consumes a view of the *published bytes*. Neither
table validity nor the resource theorem needs a new encoding premise.
The caller supplies the frame and register contents at allocator entry. -/

namespace M0.Runtime.Geometry.Pipeline
open MachCSL LeanRV64D M0.Bare M0.Mapped M0.Early M0.Regions.Normalize
open M0.Runtime.Geometry.Normalize M0.FrameMeta

set_option maxHeartbeats 3200000
set_option maxRecDepth 65536

open Iris M0.Runtime.Allocation M0.Runtime.Geometry.Selection

variable {rs : List Region} {top : Nat} {bank : RamBank} {m : Memory} {vs : Bytes}

/-- The argument table is a subspan of the live EarlyBootInfo. -/
structure Publication (rs : List Region) (top : Nat) (m : Memory) (vs : Bytes) : Prop where
  sep : View.separated m
  has : View.hasSpan m (Metadata.table vs)
  fields : Metadata.PublishedTable m (Search.result rs top)

namespace Input
variable (h : Input rs top) (pub : Publication rs top m vs)
include h pub

theorem published : encodes (slice vs 0x38) (Search.result rs top) :=
  (Metadata.publishedTable_iff pub.sep pub.has h.capacity).mp pub.fields

/-- No pool-existence or low-memory hypothesis is needed to execute
the initializer on the output of the sweep and compaction loops. -/
theorem tableValid [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] (cpu : CPU) {cfg : MConf} (hc : Config (GF := GF) cfg)
    (within : imageBank.Within machine.ram) (r : RegMap) (xs d : Bytes) :
    (tableContract (GF := GF) cpu (Search.result rs top) r xs d vs).Valid phys (T cpu) cpu cfg :=
  Selection.tableValid cpu hc within (soundRows h.table) h.nonempty h.capacity r xs d vs (h.published pub)

theorem «initialize» (mem : Backing rs top bank) (image : imageBank.Within bank)
    (lo : 4096 ≤ bank.base) (r : RegMap) (xs d : Bytes)
    (ra : PAddr) (ns : List Nat) (bounded : ∀ n ∈ ns, Batch.Bounded n) :
    let output := Search.result rs top
    let pools := vacant.select output
    ∃ t, Early.run Allocator.checkPC (entryState r xs d vs)
      ((pre ++ trace vacant output) ++ (finish pools.hasHigh).flatten) bank = some (Allocator.retPC,t) ∧
      inspectFor pools t = some (Allocator.tableMem vs) ∧
      Batch.Result (h.backed mem).arena (caller t ra) pools.cursors ns (freeRows output) bank :=
  (h.backed mem).initialize h.capacity image lo r xs d vs (h.published pub) ra ns bounded

end Input
end M0.Runtime.Geometry.Pipeline
