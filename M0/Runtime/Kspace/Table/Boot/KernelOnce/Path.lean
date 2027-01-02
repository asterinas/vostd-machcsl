import M0.Runtime.Kspace.Table.Boot.KernelOnce.Caller

/-! Use live memory ownership to recover the byte read by the caller
from the same word needed for the later compare-exchange. -/
namespace M0.Runtime.Kspace.Table.Boot.KernelOnce
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Pool.Transfer (Slots)
open Report (Word)
open PadIntegral (Read)
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 2600000

open KernelFields (tablePA)
variable {s t u : State} {d : Nat} {va pa ra value : PAddr}
variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (image : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K)
include hc image access

theorem execute (h : Input s d) (byte : Word s.mem (tablePA+8) 1 0) :
    ∃ t, Binary.path phys K cpu cfg entry (s.own cpu) rows KA.decGuard (t.own cpu) ∧
      Result s t d := by
  have start := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (probeRun byte)
  have invoke := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (callRun s)
  let u := finished (invoked s) d KernelFields.tableVA tablePA (s.regs.get 8)
  have jump := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (leaveRun u)
  have dec := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (guardRun u)
  exact ⟨_,(start.append invoke).append ((slow cpu hc image access h.ready).append (jump.append dec)),
    h.finish (post h.ready)⟩

theorem runAt (h : Input s d) :
    Binary.path phys K cpu cfg entry (s.own cpu) rows KA.decGuard
      iprop(∃ t : State, ⌜Result s t d⌝ ∗ t.own cpu) := by
  intro img ok
  unfold Binary.resumeAt State.own
  iintro ⟨Hw,Hc,Hclk,Hp,HT,⟨Hr,Hm⟩,HΦ⟩
  ihave %flag := Segment.subword (p := tablePA+8) (i := 0) h.tableFlag rfl (by decide) $$ Hm
  obtain ⟨t,path,out⟩ := execute cpu hc image access h flag
  have step := path img ok
  unfold Binary.resumeAt State.own at step
  iapply step
  iframe Hw Hc Hclk Hp HT Hr Hm
  iintro Hc Hclk Hp HT Ht
  iapply HΦ $$ Hc Hclk Hp HT
  iexists t
  iframe Ht
  ipureintro
  exact out

end M0.Runtime.Kspace.Table.Boot.KernelOnce
