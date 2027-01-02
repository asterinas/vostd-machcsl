import M0.Runtime.Kspace.Table.Boot.KernelStart.Resume
import M0.Runtime.Kspace.Table.Boot.KernelResume.Fence.Return

/-! Discharge the translation obligations of the epilogue using the
installed page table. No translation premise is needed from firmware. -/
namespace M0.Runtime.Kspace.Table.Boot.KernelStart
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 2200000

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {b : BootConfig} {s u : State} {img : Image} {r : FreeRAM} {x : BitVec 32}
    {a word parent : PAddr} {real : BootImage} {rsw : Nat → BitVec 2}

def resources (b : BootConfig) (real : BootImage) (r : FreeRAM) (a word parent : PAddr)
    (cpu : CPU) (rsw : Nat → BitVec 2) : IProp GF :=
  resumePages b real r a word parent cpu rsw (fresh b real r a word parent cpu rsw)

theorem resumeCaller [BootWindow] {cfg : MConf} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (ram : b.ram.Within machine.ram)
    (h : Completed img b s u r a x word parent) (small : Cursor.wide b.limit = false) :
    Binary.transition phys (Tree.token (GF := GF) cpu b rsw)
      (resources b real r a word parent cpu rsw) cpu (finalConfig b a cfg) (finalPC b)
      iprop(u.own cpu ∗ outputPages b real r a word parent) resumeRows (resumePC b)
      iprop(∃ z : State, ⌜Returned img b s z r a x word parent⌝ ∗ z.own cpu) := by
  unfold resources
  refine resumeWith cpu hc image ram h small _ (fun yes => freshOf h yes small) ?_
  intro yes
  exact ⟨freshCtx cpu,fun va lo hi => freshFetch cpu hc ram h yes small va ⟨lo,hi⟩,
    freshLoad cpu hc ram h yes small⟩

end M0.Runtime.Kspace.Table.Boot.KernelStart
