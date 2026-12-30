import M0.Runtime.Kspace.Pool.Fallback.Proof
import M0.Runtime.Kspace.Pool.Acquire.Link
import M0.Runtime.Kspace.Pool.GlobalCall.Link
import M0.Runtime.Kspace.Pool.GlobalSearch.Link

/-! Preserve the translation and the actual global pool between the
AMO, call and search. The requested order determines the lower bound
of the search. The selected model determines the exit PC. -/
namespace M0.Runtime.Kspace.Pool.Fallback
open MachCSL M0.Early M0.Mapped Metadata FrameAllocator Allocation
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 2100000

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    {b : BootConfig} {model : Lists.Model} {req : Nat} {s : State}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K)

include hc bank access

theorem run (p : Plan b) (h : Ready b model req s) :
    ∃ t, Binary.path phys K cpu cfg entry (s.own cpu) rows (exitPC model req) (t.own cpu) ∧
      Post model req s t := by
  have start : Acquire.Ready s := ⟨h.global,h.unlocked,by decide +kernel⟩
  obtain ⟨u,acquire,take⟩ := Acquire.run cpu hc bank access start
  have nz : u.regs.get 9 ≠ 0 := by
    rw [take.keeps _ (by decide),h.order]
    have lo := h.positive
    have hi := h.small
    intro eq
    have same := congrArg BitVec.toNat eq
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at same
    change req = 0 at same
    omega
  obtain ⟨v,call,guard⟩ := GlobalCall.run (GlobalCall.ready take h.global h.sp h.stack) nz
    (h.stack.keep take.writes.toShape) Miss.Frame.layout
  obtain ⟨t,search,post⟩ := GlobalSearch.run (prepared p h take guard)
  have invoke := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ call
  exact ⟨t,(acquire.append invoke).append (search.path cpu hc bank access),⟨u,v,take,guard,post⟩⟩

theorem valid (p : Plan b) (h : Ready b model req s) :
    (contract cpu model req s).Valid phys K cpu cfg := by
  obtain ⟨t,path,post⟩ := run cpu hc bank access p h
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply path.consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact post

end M0.Runtime.Kspace.Pool.Fallback
