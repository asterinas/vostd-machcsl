import M0.Runtime.Kspace.Table.Guard.Proof
import M0.Runtime.Metadata.Borrow.Guard.Link

/-! Compose the existing CSR and guard-body proofs with the two call
sites. The next instruction is the first LR/SC lock helper instruction. -/
namespace M0.Runtime.Kspace.Table.Guard
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Iris Iris.BI Iris.ProofMode
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

variable {s t : State} {a : PAddr} {x : BitVec 32}

theorem primary (descriptor : s.regs.get 8 = Slot.va a 0) (aligned : a.toNat % 4096 = 0)
    (gp : s.regs.get 3 = KA.cpuLocal) (counter : Word s.mem (physical KA.preemptInfo) 4 x) :
    Ready s a x := by
  refine ⟨⟨?_,?_⟩,descriptor,aligned⟩
  all_goals rw [Borrow.Guard.counter,gp]
  · decide +kernel
  exact counter

theorem afterClear (post : Clear.Isolated s t a) (aligned : a.toNat % 4096 = 0)
    (gp : s.regs.get 3 = KA.cpuLocal) (counter : Word s.mem (physical KA.preemptInfo) 4 x) :
    Ready t a x :=
  primary post.descriptor aligned ((post.keep 3 (by decide)).trans gp) (by rw [post.mem]; exact counter)

theorem Post.primary (post : Post s t a x) (gp : s.regs.get 3 = KA.cpuLocal) :
    Word t.mem (physical KA.preemptInfo) 4 (x+1) ∧
    Writes s.mem t.mem (physical KA.preemptInfo) 4 := by
  have ok := And.intro post.counter post.writes
  rw [Borrow.Guard.counter,gp] at ok
  exact ok

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (bank : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K)

include hc bank access

theorem run (h : Ready s a x) :
    ∃ t, Binary.path phys K cpu cfg entry (s.own cpu) rows exitPC (t.own cpu) ∧
      Post s t a x := by
  have enter := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (enterRun s)
  have start := Borrow.Guard.disabled cpu hc access (called s) .enter
  have ready : Borrow.Guard.Ready x (called s) := ⟨h.covered,h.word⟩
  obtain ⟨t,exec,out⟩ := Borrow.Guard.runAt .enter ready
  have target : jumpPc ((called s).regs.get 1) = resumePC := by
    change jumpPc resumePC = _
    decide +kernel
  rw [target] at exec
  have body := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ exec
  have args := setupRun ((held out 8 (by decide)).trans h.descriptor) h.aligned
  have setup := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ args
  exact ⟨_,(enter.append (start.append body)).append setup,post h out⟩

theorem valid (h : Ready s a x) :
    (contract (GF := GF) cpu s a x).Valid phys K cpu cfg := by
  obtain ⟨t,path,out⟩ := run cpu hc bank access h
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply path.consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact out

end M0.Runtime.Kspace.Table.Guard
