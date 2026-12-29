import M0.Runtime.Metadata.Borrow.Pack.Proof

/-! Obtain the byte loads at the call boundary from actual ownership of
the halfword written by SH. Shorter shadowing spans are impossible. -/
namespace M0.Runtime.Metadata.Borrow.Pack
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation
open Reserve (Level)
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 1600000

variable {s : State} {a : PAddr}

theorem valid [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K) (h : Ready s a) (l : Level := .root) :
    (contract (GF := GF) cpu s a l).Valid phys K cpu cfg := by
  have path := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (run l h)
  unfold Binary.Contract.Valid
  dsimp only [contract,Segment.contract]
  apply Binary.path.consequence path .rfl
  obtain ⟨word,page,writes⟩ := filled h
  obtain ⟨_,_,lo,hi,_,_,_,adj⟩ := h.layout
  unfold State.own
  iintro ⟨Hr,Hm⟩
  ihave %tag := Segment.subword (p := physical (start (s.regs.get 2))) (i := 0)
    word rfl (by decide) $$ Hm
  ihave %flags := Segment.subword (i := 1) word adj (by decide) $$ Hm
  iexists (State.mk (result s.regs l) (saved s a))
  iframe Hr Hm
  ipureintro
  refine ⟨rfl,rfl,rfl,rfl,⟨lo,tag⟩,⟨hi,flags⟩,?_,writes⟩
  change PadIntegral.Read imageBank (saved s a) (start (s.regs.get 2)+8) 8 a
  rw [start,BitVec.add_assoc]
  exact page

end M0.Runtime.Metadata.Borrow.Pack
