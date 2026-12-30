import M0.Runtime.Kspace.Pool.BalanceCall.Proof
import M0.Runtime.Kspace.Pool.GlobalReturn.Spec

/-! Exact-size requests and failures reach the same balancing function.
A successful strict inequality exits at the separate tail branch. -/
namespace M0.Runtime.Kspace.Pool.BalanceCall
open MachCSL M0.Early M0.Mapped Allocation FrameAllocator
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 1400000

variable {s u : State} {r : RegMap} {success : Bool} {req : Nat}

theorem Post.restored {t : State} (call : Post s t) (ret : GlobalReturn.Post success u r s) :
    ∀ i ∈ [2,8,9,18,21,22,23,24,25,26,27], t.regs.get i = r.get i := by
  have ok : ∀ j ∈ ([2,8,9,18,21,22,23,24,25,26,27] : List (BitVec 5)),
      j ∉ [1,10,11,19,20] ∧ j ∈ [1,2,8,9,18,19,20,21,22,23,24,25,26,27] := by decide +kernel
  exact fun i hi => (call.keeps i (ok i hi).1).trans (ret.regs i (ok i hi).2)

theorem ready (ret : GlobalReturn.Post success u r s) (small : req < 32)
    (order : r.get 9 = BitVec.ofNat 64 req) (bytes : r.get 8 = Buddy.size req) :
    Ready s success req := ⟨⟨small,(ret.regs _ (by decide)).trans order,ret.a0⟩,
      (ret.regs _ (by decide)).trans bytes⟩

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (bank : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K)

include hc bank access

theorem checkPath (h : Args s success req) :
    Binary.path phys K cpu cfg entry (s.own cpu) checkRows (nextPC s success req)
      ((tested s success req).own cpu) := by
  have start := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (saveRun s _)
  have step := Buddy.shiftAt cpu hc access shiftPC 10 10 9 shift (s := saved s)
    (v := Buddy.size req) (by
      change (4096 : PAddr) <<< Sail.BitVec.extractLsb (s.regs.get 9) 5 0 = _
      rw [h.order,Buddy.shift_eq h.small])
  have check := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (checkRun h _)
  exact (start.append step).append check

theorem noTail (h : Args s success req) (skip : splitTag s success req = false) :
    ∃ t, Binary.path phys K cpu cfg entry (s.own cpu) rows exitPC (t.own cpu) ∧ Post s t := by
  have check := checkPath cpu hc bank access h
  rw [nextPC,skip] at check
  have call := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (callRun s success req _)
  exact ⟨_,check.append call,postOf s success req⟩

theorem path (h : Ready s success req) :
    ∃ t, Binary.path phys K cpu cfg entry (s.own cpu) rows exitPC (t.own cpu) ∧ Post s t :=
  noTail cpu hc bank access h.toArgs (exactSize h)

theorem valid (h : Ready s success req) : (contract cpu s).Valid phys K cpu cfg := by
  obtain ⟨t,exec,done⟩ := path cpu hc bank access h
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply exec.consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact done

end M0.Runtime.Kspace.Pool.BalanceCall
