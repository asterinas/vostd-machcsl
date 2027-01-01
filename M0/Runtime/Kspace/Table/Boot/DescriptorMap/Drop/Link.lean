import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Drop.Proof

/-! Reuse the same destructor body for both kernel-table iterators. -/
namespace M0.Runtime.Kspace.Table.Boot.DescriptorMap.Drop
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Linear Linear.Fill

set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

variable {s t : State} {b : BootConfig} {child : PAddr}

theorem run [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K)
    (h : Ready b s child) :
    ∃ t, Binary.path phys K cpu cfg entry (s.own cpu) rows KA.unlockCursor (t.own cpu) ∧
      Post b s t child :=
  DirectMap.Drop.runFrom cpu hc image access h (callRun h.stack)

end M0.Runtime.Kspace.Table.Boot.DescriptorMap.Drop
