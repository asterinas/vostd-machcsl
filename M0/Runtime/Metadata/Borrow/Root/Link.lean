import M0.Code.Advance
import M0.Boot.Paging.Read
import M0.Runtime.Metadata.Borrow.Root.Proof

/-! Enter the recursive boot page table walker with the root installed
in the live supervisor configuration and the level count from the ELF. -/
namespace M0.Runtime.Metadata.Borrow.Root
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation
open Acquire (initPC)
open Iris Iris.BI Iris.ProofMode

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {s : State} {cfg : MConf}

theorem valid (cpu : CPU) (hc : Config (GF := GF) cfg)
    (bank : imageBank.Within machine.ram) :
    (contract (GF := GF) cpu s).Valid phys (T cpu) cpu cfg := by
  have first := execSpecF_csrr_satp (GF := GF) cpu (.own 1) cfg false hc.hok.1
    initPC (rv_next% initPC [1]) 10 (by decide) s.regs
  have op : csr.op.ast = .CSRReg (0x180#12,.Regidx 0#5,.Regidx 10,.CSRRS) := by rfl
  rw [← op, readback hc] at first
  have last := Early.run_pathIn bank cpu cfg hc _ _ _ _ _ (run s)
  unfold Binary.Contract.Valid
  dsimp only [contract,rows]
  refine step (i := csr) hc ((first.frame (Early.owns s.mem)).frameL _) ?_
  apply Binary.path.consequence last
  · dsimp only [State.own,State.set]
    iintro H
    iexact H
  iintro H
  iexists State.mk (result s.regs) s.mem
  iframe H
  ipureintro
  exact postOf s

theorem fromInit (cpu : CPU) (hc : Config (GF := GF) cfg)
    (bank : imageBank.Within machine.ram) :
    path (GF := GF) cpu cfg initPC (s.own cpu) rows dfsPC
      iprop(∃ t : State, ⌜Post s t⌝ ∗ t.own cpu) :=
  valid cpu hc bank

end M0.Runtime.Metadata.Borrow.Root
