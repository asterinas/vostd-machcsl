import M0.Runtime.Kspace.Table.AllocEntry.EncodeChild.Proof

/-! Feed the child level and packed PteScalar to the existing
from_repr proof. No additional PTE encoding axiom is needed. -/
namespace M0.Runtime.Kspace.Table.AllocEntry.EncodeChild
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 1900000

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} {b : BootConfig}
    {s : State} {a : PAddr} {d : Nat} {l : BitVec 8}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (image : imageBank.Within machine.ram)
    (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)

include hc image p cov ram

theorem prepare (h : Input b s a d l) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg lockReturn (s.own cpu)
      fillRows Update.fromReprPC ((packed s a d l).own cpu) := by
  have access := Tree.access cpu hc b rsw
  have save := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (saveRun h)
  have read := loadLevel (rsw := rsw) (s := saved s a) cpu hc p cov ram h.frame
    childPC child 21 11 h.slot h.level
  have write := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (packRun h)
  exact (save.append read).append write

theorem valid (h : Input b s a d l) :
    (contract (GF := GF) cpu s a d).Valid phys (Tree.token cpu b rsw) cpu cfg := by
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply (prepare (rsw := rsw) cpu hc image p cov ram h).append
  unfold Encode.rows
  intro code ok
  unfold Binary.resumeAt State.own
  iintro ⟨Hw,Hc,Hclk,Hp,HT,⟨Hr,Hm⟩,HΦ⟩
  ihave %args := ready (hlc := hlc) (GF := GF) h $$ Hm
  obtain ⟨t,exec,out⟩ := Encode.run args
  have ra : jumpPc ((packed s a d l).regs.get 1) = reprReturn := by
    change jumpPc reprReturn = reprReturn
    decide +kernel
  rw [ra] at exec
  have path := Early.run_pathWith image cpu cfg hc (Tree.access cpu hc b rsw) _ _ _ _ _ exec code ok
  unfold Binary.resumeAt State.own at path
  iapply path
  iframe Hw Hc Hclk Hp HT Hr Hm
  iintro Hc Hclk Hp HT Ht
  iapply HΦ $$ Hc Hclk Hp HT
  iexists t
  iframe Ht
  ipureintro
  exact post h out

end M0.Runtime.Kspace.Table.AllocEntry.EncodeChild
