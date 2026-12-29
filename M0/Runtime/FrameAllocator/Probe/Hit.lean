import M0.Runtime.FrameAllocator.Probe.Proof
import M0.Runtime.FrameAllocator.Enlist.Read

/-! Both list states load the same buddy tag, then inspect the
list's ID. A nonzero ID skips the atomic allocation. -/
namespace M0.Runtime.FrameAllocator.Probe
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Metadata Metadata.Borrow Allocation
open PadIntegral (Read load branch)
open Report (Word)
open Iris

set_option maxRecDepth 65536
set_option maxHeartbeats 1400000

variable {b : BootConfig} {s t : State} {lo id owner : PAddr} {k : Nat}

private def checkOps := rv_ops% check

def inspected (t : State) (lo : PAddr) (k : Nat) (v owner : PAddr) :=
  ((t.set 10 (Unused.cursor (Buddy.buddyAddr lo k))).set 11 v).set 12 owner

theorem checkRun (v : PAddr) (small : k < 32) (list : t.regs.get 8 = Buddy.buddyVA k)
    (word : Word t.mem (field k) 8 owner) :
    Early.run checkPC ((t.set 10 (Unused.cursor (Buddy.buddyAddr lo k))).set 11 v)
      check imageBank = some (target true owner,inspected t lo k v owner) := by
  have data : Read imageBank t.mem (Buddy.buddyVA k + 24) 8 owner := ⟨Buddy.legalVA small 24,word⟩
  have cond : bcond .BEQ owner 0 = decide (owner = 0) := by
    apply Bool.eq_iff_iff.mpr
    simp [bcond]
  apply Instruction.link (ops := checkOps) (by kernel_rfl)
  unfold checkOps Early.State.set
  erw [load (op := .ld) (x := owner) data (by exact congrArg (·+24) list),
    branch (dest := ListId.entry .probe) (decide (owner = 0)) (by decide +kernel)
      (by exact cond) (by kernel_rfl)]
  simp only [decide_eq_true_eq]
  rfl

theorem checked (keep : Keeps s t) (writes : Writes s.mem t.mem (physical Insert.dst) 16)
    (list : t.regs.get 8 = Buddy.buddyVA k) {v : PAddr} (diff : v ≠ id) :
    Checked s (inspected t lo k v owner) k id owner true := by
  refine ⟨?_,writes,fun _ => ⟨list,diff,rfl⟩⟩
  intro i hi
  have old := keep i hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl <;> exact old

theorem inspect [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
    (h : Search b s lo k id) (word : Word s.mem (field k) 8 owner) :
    ∃ u, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg entry (s.own cpu)
      (trace b lo k) (target (assigned b lo k) owner) (u.own cpu) ∧
      Checked s u k id owner (assigned b lo k) := by
  have access := Tree.access cpu hc b rsw
  obtain ⟨t,run,keep,writes,landed⟩ := approachRun h
  have first := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ run
  unfold trace
  cases active : assigned b lo k
  · rw [active] at first
    exact ⟨_,first,⟨keep,writes,by intro yes; contradiction⟩⟩
  rw [active] at first
  obtain ⟨list,f,ok⟩ := landed active
  obtain ⟨v,tagWord,diff⟩ := h.tag f
  have sp : t.regs.get 2 = Insert.sp := (keep 2 (by decide)).trans h.sp
  have start := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (pointerRun (u := t) sp ok)
  have dyn := Slot.dynamic (rsw := rsw) cpu hc p cov ram f 7 (by decide)
  have data := writes.keep tagWord
    (.inl (Nat.le_trans (by decide +kernel) (f.afterDataAt p 7 (by decide))))
  have read := Enlist.load cpu hc access (s := t.set 10 (Unused.cursor (Buddy.buddyAddr lo k)))
    dyn readPC tag 10 11 56 v rfl data
  have available := writes.keep word (.inl (Nat.le_trans (by decide +kernel) (fieldAfter h.small)))
  have test := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _
    (checkRun (lo := lo) (t := t) v h.small list available)
  exact ⟨_,first.append ((start.append read).append test),checked keep writes list diff⟩

end M0.Runtime.FrameAllocator.Probe
