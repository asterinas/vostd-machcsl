import M0.Runtime.Metadata.Borrow.Guard.Proof

/-! Return from either preemption helper to the borrower. Config supplies SIE=0.
Neither the generic helper nor its instantiation assumes that the count
is zero or that the update cannot wrap. -/
namespace M0.Runtime.Metadata.Borrow.Guard
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation
open Iris Iris.BI Iris.ProofMode

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {s out : State} {x : BitVec 32} {cfg : MConf}

theorem disabled {K : IProp GF} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (access : Mapped.Access cpu cfg K) (s : State) (d : Direction) :
    Binary.path phys K cpu cfg (pc d) (s.own cpu) (statusRows d) (pc d+8)
      ((s.set 10 0).own cpu) := by
  cases d
  · exact M0.Runtime.Atomic.statusBranchWith cpu hc access s guardPC 10 .BNE 0x20
      loadStatus maskStatus branchStatus
  exact M0.Runtime.Atomic.statusBranchWith cpu hc access s releasePC 10 .BNE 0x20
    releaseLoad releaseMask releaseBranch

theorem validWith {K : IProp GF} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (bank : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K)
    (d : Direction) (h : Ready x s) :
    (contractAt (GF := GF) cpu d x s).Valid phys K cpu cfg := by
  obtain ⟨t,exec,post⟩ := runAt d h
  have start := disabled cpu hc access s d
  have path := start.append (Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ exec)
  unfold Binary.Contract.Valid
  dsimp only [contractAt]
  apply Binary.path.consequence path .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact post

theorem valid (cpu : CPU) (hc : Config (GF := GF) cfg)
    (bank : imageBank.Within machine.ram) (h : Ready x s) :
    (contract (GF := GF) cpu x s).Valid phys (T cpu) cpu cfg :=
  validWith cpu hc bank (Mapped.Access.boot cpu hc) .enter h

theorem fromBorrow (cpu : CPU) (hc : Config (GF := GF) cfg)
    (bank : imageBank.Within machine.ram) (post : Borrow.Post s out) (gp : bootGP out.regs)
    (word : Report.Word out.mem (KA.highPA KA.preemptInfo) 4 x) :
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
