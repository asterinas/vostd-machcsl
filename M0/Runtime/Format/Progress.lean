import M0.Runtime.Format.Resume
import M0.Runtime.Format.Unlock.Link
import M0.Runtime.Metadata.DescriptorPath

/-! The reserved code includes the existing descriptor program. Take
the entire allocated interval, then initialize exactly the records
reachable through the bootstrap direct map. -/
namespace M0.Runtime.Input
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Early M0.Mapped Format
open Metadata.Descriptor (Resume Through)

set_option maxHeartbeats 4200000
set_option maxRecDepth 65536

theorem consoleKeepsRuns : KeepsRuns Console.program := by
  intro bank pc dest s t n h
  unfold Console.program
  rw [Replay.Program.run_reserve]
  exact Replay.Program.run_insert blank (Replay.Program.run_insert Format.fresh h)

def descriptorPost (b : BootConfig) (real : BootImage) (s out : State) : Prop :=
  Through b s (fun j => real.byte ((selectedCursor b).tail.toNat + j)) out (descriptorCount b)

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw)

def descriptorPool := i.afterDescriptorsFor Console.program

variable [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

theorem progress (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c) {s : State}
    (geo : Geometry.Suitable i.config) (pre : Resume i.config s) (real : BootImage)
    {img : Image} (code : Console.Linked img) :
    ∃ out : State,
      path (GF := GF) cpu c FrameMeta.resumePC
        iprop(s.own cpu ∗ real.pool (i.tailPool.takeRows Console.program.rows).free)
        Console.program.rows (descriptorPC i.config)
        iprop(out.own cpu ∗ real.pool i.descriptorPool.free) ∧ descriptorPost i.config real s out :=
  i.descriptorInitPathFor cpu hc geo pre real code.programCode consoleKeepsRuns

end M0.Runtime.Input
