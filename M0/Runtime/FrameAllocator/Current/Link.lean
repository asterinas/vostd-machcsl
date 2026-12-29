import M0.Runtime.FrameAllocator.Current.Proof

/-! Follow the SIE-clear branch under the caller's translation token. -/
namespace M0.Runtime.FrameAllocator.Current
open MachCSL M0.Early M0.Mapped Allocation Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 32768

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    {s : State} {ra : PAddr} {id : BitVec 32}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K)

include hc bank access

theorem path (h : Ready s ra id) :
    ∃ t, Binary.path phys K cpu cfg entry (s.own cpu) rows ra (t.own cpu) ∧ Post s t id := by
  have off : Binary.path phys K cpu cfg entry (s.own cpu) csrRows addressPC
      ((s.set 10 0).own cpu) :=
    M0.Runtime.Atomic.statusBranchWith cpu hc access s entry 10 .BNE 0x1c
      csrRows[0].2 csrRows[1].2 csrRows[2].2
  obtain ⟨t,read,post⟩ := run h
  exact ⟨t,off.append (Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ read),post⟩

theorem valid (h : Ready s ra id) : (contract (GF := GF) cpu s ra id).Valid phys K cpu cfg := by
  obtain ⟨t,p,post⟩ := path cpu hc bank access h
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply p.consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact post

end M0.Runtime.FrameAllocator.Current
