import M0.Runtime.Metadata.Borrow.Guard.Proof

/-! Return from `inc_guard_count` to the borrower. Config supplies SIE=0.
Neither the generic helper nor its instantiation assumes that the count
is zero or that incrementing it cannot wrap. -/
namespace M0.Runtime.Metadata.Borrow.Guard
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation
open Iris Iris.BI Iris.ProofMode

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {s out : State} {x : BitVec 32} {cfg : MConf}

theorem valid (cpu : CPU) (hc : Config (GF := GF) cfg)
    (bank : imageBank.Within machine.ram) (h : Ready x s) :
    (contract (GF := GF) cpu x s).Valid phys (T cpu) cpu cfg := by
  obtain ⟨t,exec,post⟩ := run h
  have take : status.run imageBank s = some (guardPC+8,s.set 10 0) := by rfl
  have start := status.sound cpu hc bank take
  have path := start.append (Early.run_pathIn bank cpu cfg hc _ _ _ _ _ exec)
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply Binary.path.consequence path
  · iintro H; iexact H
  iintro H
  iexists t
  iframe H
  ipureintro
  exact post

theorem fromBorrow (cpu : CPU) (hc : Config (GF := GF) cfg)
    (bank : imageBank.Within machine.ram) (post : Borrow.Post s out) (gp : bootGP out.regs)
    (word : Report.Word out.mem 0x8028b980 4 x) :
    path (GF := GF) cpu cfg guardPC (out.own cpu) rows guardReturn
      iprop(∃ t : State, ⌜Post x out t⌝ ∗ t.own cpu) := by
  have h : Ready x out := by
    constructor
    · rw [counter,show out.regs.get 3 = KA.cpuLocal from gp]
      decide +kernel
    rw [counter,show out.regs.get 3 = KA.cpuLocal from gp]
    exact word
  have target : jumpPc (out.regs.get 1) = guardReturn := by
    rw [post.regs]
    change jumpPc guardReturn = guardReturn
    decide +kernel
  rw [← target]
  exact valid cpu hc bank h

end M0.Runtime.Metadata.Borrow.Guard
