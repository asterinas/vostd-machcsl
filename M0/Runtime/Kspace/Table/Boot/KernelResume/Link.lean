import M0.Runtime.Kspace.Table.Boot.KernelResume.Proof

/-! Connect the return site to the linked call. The old caller's
saved register slots may be reused by the activation frame. -/
namespace M0.Runtime.Kspace.Table.Boot.KernelResume
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Report (Word)
open PadIntegral (Read)
open Iris Iris.BI Iris.ProofMode
open KernelFields (tableVA tablePA)

set_option maxRecDepth 65536
set_option maxHeartbeats 2300000

variable {s t : State} {sp value : PAddr}

theorem readyAt (stack : s.regs.get 2 = sp) (room : Has s.mem (physical (slot sp)) 8)
    (data : Word s.mem tablePA 8 value) (flag : Word s.mem (tablePA+8) 1 2)
    (fits : Fits sp := by decide +kernel) : Ready s sp value :=
  ⟨⟨data,flag⟩,stack,fits,room⟩

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (image : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K)
include hc image access

theorem returnToCaller (ra : s.regs.get 1 = Kspace.Record.returnPC) :
    Binary.path phys K cpu cfg retPC (s.own cpu) (code ret) entry (s.own cpu) :=
  Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (retRun ra)

theorem valid (h : Ready s sp value) :
    (contract (GF := GF) cpu s sp value).Valid phys K cpu cfg := by
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply (Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (execute h)).consequence .rfl
  iintro H
  iexists result s sp value
  iframe H
  ipureintro
  exact post h

theorem run (h : Ready s sp value) :
    Binary.path phys K cpu cfg entry (s.own cpu) rows refPC
      iprop(∃ t : State, ⌜Post s t sp value⌝ ∗ t.own cpu) :=
  valid cpu hc image access h


end M0.Runtime.Kspace.Table.Boot.KernelResume
