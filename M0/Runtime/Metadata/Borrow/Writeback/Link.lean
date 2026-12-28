import M0.Runtime.Metadata.Borrow.Writeback.Proof

/-! Link all recursive invocations to the initial boot table. The
contract returns ownership of the same tables with two marked PTEs. -/
namespace M0.Runtime.Metadata.Borrow.Writeback
open MachCSL LeanRV64D M0.Early M0.Mapped
open Allocation (imageBank)
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 2100000

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cfg : MConf} {r s : State}

theorem valid (cpu : CPU) (hc : Config (GF := GF) cfg)
    (bank : imageBank.Within machine.ram) (root : Root.Post r s)
    (ptr : s.regs.get 2 = FrameMeta.metaSP + (-224)) (space : Walk.StackSpace s.mem) :
    let k := contract (GF := GF) cpu s
    Binary.transition phys (T cpu) (Pointer.hold cpu Pointer.bothDone)
      cpu cfg k.entry k.pre k.code k.exitPC k.post := by
  dsimp only [contract]
  intro img ok
  have start := Replay.Program.embed (ys := allRows)
    (Traversal.beforeStore cpu hc bank root ptr space) (fun _ h => List.mem_append_left _ h) img ok
  unfold resumeAt at start
  unfold Binary.resumeAt
  iintro ⟨#Hw,Hc,Hclk,Hp,HT,⟨Hs,Htables,Hlast⟩,HΦ⟩
  iapply start
  iframe Hw Hc Hclk Hp HT Hs Htables
  iintro Hc Hclk Hp HT ⟨%t,%atSD,Ht,Htables⟩
  have finish := fromStore cpu hc bank root atSD img ok
  unfold Binary.resumeAt at finish
  iapply finish
  iframe Hw Hc Hclk Hp HT Ht Hlast
  iintro Hc Hclk Hp HT ⟨%x,%post,Hx,Hlast⟩
  iapply HΦ $$ Hc Hclk Hp HT
  iexists x
  iframe Hx Hlast Htables
  ipureintro
  exact post

end M0.Runtime.Metadata.Borrow.Writeback
