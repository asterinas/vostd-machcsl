import M0.Runtime.Kspace.Table.Boot.KernelExit.Effect
import M0.Runtime.Kspace.Table.Boot.KernelOnce.Link

/-! The Once slow path returns straight into dec_guard_count. Its two
published fields are disjoint from the CPU-local counter. The next PC
is the return instruction, with the actual stack values in registers. -/
namespace M0.Runtime.Kspace.Table.Boot.KernelExit
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Report (Word)
open PadIntegral (Read)
open Iris Iris.BI Iris.ProofMode

set_option maxHeartbeats 2800000
set_option maxRecDepth 65536

variable {b : BootConfig} {s u t : State} {inv : Cached.Inventory} {a : PAddr}
  {x : BitVec 32} {r : RegMap}

def finishRows := KernelOnce.rows ++ rows

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF}

theorem finish (cpu : CPU) (hc : Config (GF := GF) cfg) (image : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K) (unlocked : KernelMap.Unlocked b s inv a) :
    Binary.path phys K cpu cfg KernelMap.nextPC (s.own cpu) finishRows returnPC
      iprop(∃ t : State, ⌜Released s t⌝ ∗ t.own cpu) := by
  refine Binary.path.bind (post := KernelOnce.Returned s) (own := fun u : State => u.own cpu)
    (KernelOnce.run cpu hc image access unlocked) ?_
  intro u pub
  obtain ⟨x,r,h⟩ := ready pub unlocked.caller
  have run := valid cpu hc image access h
  unfold Binary.Contract.Valid at run
  dsimp only [contract] at run
  apply run.consequence .rfl
  iintro ⟨%t,%out,Ht⟩
  iexists t
  iframe Ht
  ipureintro
  exact ⟨u,x,r,pub,h,out⟩

end M0.Runtime.Kspace.Table.Boot.KernelExit
