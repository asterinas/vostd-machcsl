import M0.Runtime.Metadata.Borrow.Unlock.Proof
import M0.Runtime.Metadata.Borrow.Segment.Subword

/-! Exclusive word ownership rules out short spans shadowing the lock,
so a separate layout hypothesis for the byte store is unnecessary. -/
namespace M0.Runtime.Metadata.Borrow.Unlock
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation
open PadIntegral (Read)
open Iris Iris.BI
open Iris.ProofMode

theorem valid [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    {s : State} {table : PAddr}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K) (h : Ready s table) :
    (contract (GF := GF) cpu s table).Valid phys K cpu cfg := by
  unfold Binary.Contract.Valid
  dsimp only [contract,Segment.contract]
  intro img ok
  unfold State.own
  iintro ⟨Hw,Hc,Hclk,Hp,HK,⟨Hr,Hm⟩,HΦ⟩
  ihave %full := Segment.whole h.held (by decide) $$ Hm
  have path := Segment.valid (post := fun t => Post s t table) cpu hc bank access (run h full)
  unfold Binary.Contract.Valid at path
  dsimp only [Segment.contract] at path
  unfold State.own at path
  iapply path img ok
  iframe Hw Hc Hclk Hp HK Hr Hm HΦ

end M0.Runtime.Metadata.Borrow.Unlock
