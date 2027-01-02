import M0.Runtime.Late.Probe.Rcu
import M0.Runtime.Late.Probe.Chain
import M0.Runtime.Kspace.Table.Boot.KernelStart.Continue

/-! Reuse the installed table at the next three sites. The caller still
has to supply the live status bytes and executable instruction windows.
No additional translation or TLB assumptions are needed. -/
namespace M0.Runtime.Late.Probe
open MachCSL LeanRV64D M0.Early M0.Mapped
open Iris Iris.BI Iris.ProofMode
open Kspace.Table.Boot

set_option maxHeartbeats 1100000
set_option maxRecDepth 65536

open Allocation Metadata Metadata.Borrow KernelStart

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {b : BootConfig} {s z : State} {img : Image} {r : FreeRAM}
    {x : BitVec 32} {a word parent : PAddr} {real : BootImage} {rsw : Nat → BitVec 2}
    {cfg : MConf} {v : Status}

variable (cpu : CPU) (hc : Config (GF := GF) cfg)
    (ram : b.ram.Within machine.ram) (h : Returned img b s z r a x word parent)
    (yes : prepared b = true) (small : Kspace.Table.Cursor.wide b.limit = false)
include hc ram h yes small

theorem installed :
    KernelResume.Switch.Configured (GF := GF) (finalConfig b a cfg) (Tree.ppn a) ∧
    Access cpu (finalConfig b a cfg) (KernelStart.resources (GF := GF) b real r a word parent cpu rsw) := by
  constructor
  · rw [finalConfig,ite_eq_left yes]
    exact KernelResume.Switch.configured hc _
  obtain ⟨_,done,_⟩ := h.trace
  rw [KernelStart.resources,resumePages,ite_eq_left yes]
  exact ⟨freshCtx cpu,imageFetch cpu hc ram done yes small,imageLoad cpu hc ram done yes small⟩

theorem afterActivation (flags : Flags z v) :
    Binary.path phys (KernelStart.resources (GF := GF) b real r a word parent cpu rsw) cpu
      (finalConfig b a cfg) (resumePC b) (z.own cpu) allRows (stop v) ((result z v).own cpu) := by
  rw [resumePC,ite_eq_left yes]
  obtain ⟨conf,access⟩ := installed (real := real) (rsw := rsw) cpu hc ram h yes small
  exact run conf access flags

theorem toRcu {w : BitVec 32} (flag : Report.Word z.mem (phys rcu.flag) 4 w)
    (cold : nthByte (n := 4) w 0 = 0) :
    Binary.path phys (KernelStart.resources (GF := GF) b real r a word parent cpu rsw) cpu
      (finalConfig b a cfg) (resumePC b) (z.own cpu) rcuRows KA.rcuSlow ((entered z 0).own cpu) := by
  rw [resumePC,ite_eq_left yes]
  obtain ⟨conf,access⟩ := installed (real := real) (rsw := rsw) cpu hc ram h yes small
  exact enterZero conf access flag cold

end M0.Runtime.Late.Probe
