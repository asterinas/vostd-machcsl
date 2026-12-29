import M0.Runtime.FrameAllocator.Release.Proof
import M0.Runtime.Metadata.Borrow.Segment.Subword

/-! Before the store to byte one of the serial state, use ownership of
the complete word to rule out any other span selecting just the byte. -/
namespace M0.Runtime.FrameAllocator.Release
open MachCSL M0.Early M0.Mapped Allocation Format.Console.Unlock
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 32768

theorem valid [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    {d : WriteLog.Place} {s u : State} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (bank : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K) (h : Ready s u d) :
    (contract (GF := GF) cpu s u d).Valid phys K cpu cfg := by
  intro img ok
  dsimp only [contract,Metadata.Borrow.Segment.contract] at ok ⊢
  unfold Binary.resumeAt State.own
  iintro ⟨Hcode,Hc,Hclk,Hp,Hk,⟨Hr,Hm⟩,HΦ⟩
  ihave %sep := Metadata.Borrow.Segment.wholeAt (p := lockByte) (i := 1)
    h.serial (by decide +kernel) (by decide) $$ Hm
  obtain ⟨v,replay,post⟩ := run h sep
  have path := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ replay img ok
  unfold Binary.resumeAt State.own at path
  iapply path
  iframe Hcode Hc Hclk Hp Hk Hr Hm
  iintro Hc Hclk Hp Hk Hs
  iapply HΦ $$ Hc Hclk Hp Hk
  iexists v
  iframe Hs
  ipureintro
  exact post

end M0.Runtime.FrameAllocator.Release
