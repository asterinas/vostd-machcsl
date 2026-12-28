import M0.Runtime.Metadata.Borrow.Skip.Proof
import M0.Runtime.Metadata.Borrow.Root.Spec

/-! Use the identity superpage entry preserved since the first SATP
switch. The load goes through the linear mapping of the root page. -/
namespace M0.Runtime.Metadata.Borrow.Skip
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation
open Walk (loadPC)
open Iris Iris.BI Iris.ProofMode

set_option maxHeartbeats 1700000
set_option maxRecDepth 65536

variable {s t u : State} {bank : RamBank} {pte : PAddr}

theorem identity (root : Root.Post u s) (walk : Walk.Post s t) :
    Ready imageBank t (bootLeaf 0) ∧ address t = KA.rootPageTable ∧
    (advance t (bootLeaf 0)).regs.get 19 = 0xffff800080201008 := by
  have pos := walk.beginPage
  have limit := walk.endPage
  rw [Walk.start,root.root] at pos limit
  refine ⟨⟨?_,?_,by decide +kernel,?_⟩,?_,?_⟩
  · rw [pos]
    decide +kernel
  · rw [walk.regs]
    rfl
  · rw [pos,limit]
    decide +kernel
  · rw [address,pos]
    decide +kernel
  change t.regs.get 19 + 8 = _
  rw [pos]
  decide +kernel

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cfg : MConf}

theorem valid (cpu : CPU) (hc : Config (GF := GF) cfg)
    (covered : bank.Within machine.ram) (h : Ready bank s pte) :
    (contract (GF := GF) cpu s pte).Valid phys (T cpu) cpu cfg := by
  have path := Early.run_pathIn covered cpu cfg hc _ _ _ _ _ (run h)
  unfold Binary.Contract.Valid
  dsimp only [contract]
  have eq : bytesPointsTo (GF := GF) (address s) 8 (DFrac.own 1) pte =
      (Span.mk (address s) 8 (nthByte (n := 8) pte)).own := rfl
  rw [eq]
  apply Binary.path.consequence path
  · unfold withEntry State.own
    simp only [owns]
    iintro ⟨⟨Hr,Hm⟩,Hpte⟩
    iframe Hr Hpte Hm
  unfold withEntry State.own
  simp only [owns]
  iintro ⟨Hr,Hpte,Hm⟩
  iframe Hr Hm Hpte

theorem fromWalk (cpu : CPU) (hc : Config (GF := GF) cfg)
    (covered : imageBank.Within machine.ram) (root : Root.Post u s) (walk : Walk.Post s t) :
    path (GF := GF) cpu cfg loadPC
      iprop(t.own cpu ∗ bytesPointsTo KA.rootPageTable 8 (DFrac.own 1) (bootLeaf 0)) rows loadPC
      iprop((advance t (bootLeaf 0)).own cpu ∗
        bytesPointsTo KA.rootPageTable 8 (DFrac.own 1) (bootLeaf 0)) := by
  obtain ⟨ok,addr,_⟩ := identity root walk
  rw [← addr]
  exact valid cpu hc covered ok

end M0.Runtime.Metadata.Borrow.Skip
