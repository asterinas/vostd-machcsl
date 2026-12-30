import M0.Runtime.FrameAllocator.Probe.Proof

/-! Both list states load the same buddy tag, then inspect the
list's ID. A nonzero ID skips the atomic allocation. -/
namespace M0.Runtime.FrameAllocator.Probe
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Metadata Metadata.Borrow Allocation
open Report (Word)
open Iris

set_option maxRecDepth 65536
set_option maxHeartbeats 1400000

variable {b : BootConfig} {s t : State} {lo id owner : PAddr} {k : Nat}

theorem inspect [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
    (h : Search b s lo k id) (word : Word s.mem (field k) 8 owner) :
    ∃ u, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg entry (s.own cpu)
      (trace b lo k) (target (assigned b lo k) owner) (u.own cpu) ∧
      Checked s u k id owner (assigned b lo k) := by
  obtain ⟨u,exec,out⟩ := Insertion.Lookup.path cpu hc bank p (Tree.access cpu hc b rsw)
    (fun f => Slot.dynamic cpu hc p cov ram f 7 (by decide)) rankLinked linked rfl rfl (inputs h word)
  rw [routeEq,reached] at exec
  rw [reached] at out
  exact ⟨_,exec,out.keeps,out.writes,out.compared⟩

end M0.Runtime.FrameAllocator.Probe
