import M0.Runtime.Kspace.Pool.LocalBalance.Proof
import M0.Runtime.Kspace.Pool.LocalReturn.Caller

/-! Connect a successful local return to the shared balance call.
The caller supplies the requested order and exact byte count. -/
namespace M0.Runtime.Kspace.Pool.LocalBalance
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata FrameAllocator Iris
open BalanceCall (saved shifted tested passed bit over splitTag nextPC)

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

variable {s t : State} {req : Nat}
open Iris.BI Iris.ProofMode

theorem ready {u : State} {r : RegMap} (ret : LocalReturn.Returned true u r s)
    (small : req < 32) (order : r.get 9 = BitVec.ofNat 64 req) (bytes : r.get 8 = Buddy.size req) :
    Ready s req :=
  ⟨⟨⟨small,(ret.regs _ (by decide)).trans order,ret.a0⟩,ret.s3⟩,
    (ret.regs _ (by decide)).trans bytes⟩

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (bank : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K)
include hc bank access

theorem check (h : Args s req) :
    Binary.path phys K cpu cfg entry (s.own cpu) checkRows (nextPC s true req)
      ((tested s true req).own cpu) := by
  have start := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (saveRun h _)
  have step := Buddy.shiftAt cpu hc access shiftPC 10 10 9 shift (s := BalanceCall.saved s)
    (v := Buddy.size req) (by
      change (4096 : PAddr) <<< Sail.BitVec.extractLsb (s.regs.get 9) 5 0 = _
      rw [h.order,Buddy.shift_eq h.small])
  have last := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (checkRun h _)
  exact (start.append step).append last

theorem run (h : Ready s req) :
    ∃ t, Binary.path phys K cpu cfg entry (s.own cpu) rows BalanceCall.exitPC (t.own cpu) ∧
      BalanceCall.Post s t := by
  have tested := check cpu hc bank access h.args
  have skip := BalanceCall.exactSize (s := s) (req := req) (success := true) ⟨h.args.toArgs,h.bytes⟩
  rw [nextPC,skip] at tested
  have call := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (BalanceCall.callRun s true req _)
  exact ⟨_,tested.append call,BalanceCall.postOf s true req⟩

theorem valid (h : Ready s req) :
    (contract (GF := GF) cpu s).Valid phys K cpu cfg := by
  obtain ⟨t,path,done⟩ := run cpu hc bank access h
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply path.consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact done

end M0.Runtime.Kspace.Pool.LocalBalance
