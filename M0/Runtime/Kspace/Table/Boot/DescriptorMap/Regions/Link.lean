import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Regions.Proof

/-! The first tag four selects the region holding the executable.
With no such tag the machine reaches the unwrap failure site. -/
namespace M0.Runtime.Kspace.Table.Boot.DescriptorMap.Regions
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open M0.Regions.Normalize
open PadIntegral (Read)
open Report (Word)
open Iris

set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

variable {b : BootConfig} {s t u v z : State} {a lo hi : PAddr}
    {n i j : Nat} {rs : List Region} {m : Memory}

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K)
include hc image access

theorem run (h : Ready s.mem n i) :
    ∃ t, Binary.path phys K cpu cfg entry (s.own cpu) rows (target n i) (t.own cpu) ∧
      Post s t n i := by
  obtain ⟨t,path,out⟩ := execute h
  exact ⟨t,path.path cpu hc image access,out⟩

theorem valid (h : Ready s.mem n i) :
    (contract (GF := GF) cpu s n i).Valid phys K cpu cfg :=
  Route.valid cpu hc image access (execute h)

theorem runTable (table : Mark.Table rs s.mem) :
    ∃ t, Binary.path phys K cpu cfg entry (s.own cpu) rows
      (target rs.length (kernelIndex rs)) (t.own cpu) ∧
      Post s t rs.length (kernelIndex rs) :=
  run cpu hc image access (Ready.ofTable table)

end M0.Runtime.Kspace.Table.Boot.DescriptorMap.Regions
