import M0.Runtime.Kspace.Next.Proof

/-! Derive the cache lookup checkpoint under the live translation
resource. The configured interrupt state determines the CSR branch. -/
namespace M0.Runtime.Kspace.Next
open MachCSL M0.Early M0.Mapped Allocation Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 1600000

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF} {s : State} {img : Image}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K)

include hc bank access

theorem path (h : Ready s img) :
    ∃ t, Binary.path phys K cpu cfg entry (s.own cpu) rows exitPC (t.own cpu) ∧ Post s t := by
  have start := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (firstRun h)
  have off : Binary.path phys K cpu cfg csrPC ((atCsr img s).own cpu) csrRows testPC
      (((atCsr img s).set 9 0).own cpu) :=
    M0.Runtime.Atomic.statusBranchWith cpu hc access (atCsr img s) csrPC 9 .BEQ 8
      csrRows[0].2 csrRows[1].2 csrRows[2].2
  have rest := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (afterRun img s)
  exact ⟨_,(start.append off).append rest,post h⟩

theorem valid (h : Ready s img) : (contract (GF := GF) cpu s).Valid phys K cpu cfg := by
  obtain ⟨t,p,done⟩ := path cpu hc bank access h
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply p.consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact done

end M0.Runtime.Kspace.Next
