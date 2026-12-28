import M0.Runtime.Metadata.Borrow.Traversal.Link
import M0.Runtime.Metadata.Borrow.Encode.Link
import MachCSL.PteClass

/-! The conversion leaves the new word in a0. The caller still owns
the old pointer until Writeback.mark executes the following SD. -/
namespace M0.Runtime.Metadata.Borrow.Traversal
open MachCSL LeanRV64D M0.Early M0.Mapped
open Allocation (imageBank)
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

def AtStore (s t : State) := ∃ z, Post s z ∧ Encode.Post z t

variable {s t : State}

theorem AtStore.pointer (h : AtStore s t) :
    Skip.address t = pteAddr KA.l3PPN 510 ∧
    t.regs.get 10 = (Dive.Cell.child.word ||| 0x100) ∧
    ptePpn (t.regs.get 10) = KA.l2PPN ∧ uwkInv (t.regs.get 10) = false ∧
    LeanRV64D.Functions.pte_is_non_leaf (uwkFl (t.regs.get 10)) = true := by
  obtain ⟨_,_,enc⟩ := h
  rw [Skip.address,enc.cursor,enc.value]
  decide +kernel

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cfg : MConf}

theorem beforeStore (cpu : CPU) (hc : Config (GF := GF) cfg)
    (bank : imageBank.Within machine.ram) {r : State} (root : Root.Post r s)
    (ptr : s.regs.get 2 = FrameMeta.metaSP + (-224)) (space : Walk.StackSpace s.mem) :
    path (GF := GF) cpu cfg Root.dfsPC iprop(s.own cpu ∗ tables) throughConversion Update.returnPC
      iprop(∃ t : State, ⌜AtStore s t⌝ ∗ t.own cpu ∗ tables) := by
  unfold throughConversion
  refine (valid cpu hc bank root ptr space).append ?_
  intro img ok
  iintro ⟨Hw,Hc,Hclk,Hp,HT,⟨%z,%call,Hz,Htables⟩,HΦ⟩
  have encode := Encode.fromUpdate cpu hc bank call.args call.stack call.sp img ok
  unfold resumeAt at encode ⊢
  iapply encode
  iframe Hw Hc Hclk Hp HT Hz
  iintro Hc Hclk Hp HT ⟨%t,%enc,Ht⟩
  iapply HΦ $$ Hc Hclk Hp HT
  iexists t
  iframe Ht Htables
  ipureintro
  exact ⟨z,call,enc⟩

end M0.Runtime.Metadata.Borrow.Traversal
