import M0.Runtime.Kspace.Table.Advance.Spec
import M0.Runtime.Kspace.Table.Unlock.Proof
import M0.Runtime.Metadata.Steps

/-! The two loop counters remain synchronized. The conditional branch
tests for inequality with 512, so the upper bound on the current index
is needed for conversion to the natural-number loop guard. -/
namespace M0.Runtime.Kspace.Table.Advance
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open PadIntegral (core branch)
open Enter (ord)

set_option maxRecDepth 65536
set_option maxHeartbeats 1900000

variable {s : State} {b : BootConfig} {a sp child : PAddr} {i : Nat}

def bumped (s : State) (i : Nat) := s.set 20 (ord (i+1))
def unlocked (b : BootConfig) (s : State) (i : Nat) (child : PAddr) :=
  Unlock.released (bumped s i) (Unlock.flag b child)
def result (b : BootConfig) (s : State) (i : Nat) (child : PAddr) :=
  (unlocked b s i child).set 21 (Enter.offset (i+1))

theorem testRun (one : s.regs.get 19 = 1) (taken : Bool) (tag : bcond .BNE (s.regs.get 10) 1 = taken) :
    Early.run entry s test imageBank = some (if taken then nonePC else somePC,s) := by
  apply Instruction.link (ops := rv_ops% test) (by kernel_rfl)
  erw [branch (dest := nonePC) taken (by decide +kernel)
    (by change bcond .BNE (s.regs.get 10) (s.regs.get 19) = _; rw [one,tag]) (by kernel_rfl)]
  split <;> rfl

theorem enterRun (h : Ready b s a sp i child) :
    Early.run entry s (test ++ increment) imageBank = some (Unlock.entry .child,bumped s i) := by
  have eq : s.regs.get 20 + 1 = ord (i+1) := by
    rw [h.live.counter,ord,ord,BitVec.ofNat_add]
    rfl
  apply run_chain (testRun h.live.one false (by rw [h.tag]; rfl))
  apply Instruction.link (ops := rv_ops% increment) (by kernel_rfl)
  erw [Steps.addi (ord (i+1)) (by exact eq)]
  rfl

theorem guardReady (h : Ready b s a sp i child) : Unlock.Ready b (bumped s i) child .child :=
  ⟨h.guard.frame,h.guard.address,h.guard.byte⟩

theorem backRun (h : Ready b s a sp i child) :
    Early.run (Unlock.exitPC .child) (unlocked b s i child) back imageBank =
      some (nextPC i,result b s i child) := by
  have eq : s.regs.get 21 + 8 = Enter.offset (i+1) := by
    rw [h.live.shift,Enter.offset,Enter.offset,Nat.mul_succ,BitVec.ofNat_add]
    rfl
  have cmp : bcond .BNE (ord (i+1)) (s.regs.get 23) = decide (i+1 < 512) := by
    have hi := h.bound
    rw [h.live.limit,bcond,Bool.eq_iff_iff,bne_iff_ne,decide_eq_true_eq,Ne,
      ← BitVec.toNat_inj,ord,BitVec.toNat_ofNat]
    change (i+1) % 2^64 ≠ 512 ↔ _
    omega
  apply Instruction.link (ops := rv_ops% back) (by kernel_rfl)
  unfold unlocked Unlock.released
  erw [Steps.addi (Enter.offset (i+1)) (by exact eq),
    branch (dest := Enter.loopPC) (decide (i+1 < 512)) (by decide +kernel)
      (by exact cmp) (by kernel_rfl)]
  simp only [decide_eq_true_eq]
  rfl

theorem post (p : Plan b) (h : Ready b s a sp i child) :
    Post b s (result b s i child) a sp i child := by
  have release := Unlock.post (s := bumped s i) (guardReady h).byte
  have sep : apart (Unlock.flag b child) 1 (physical sp) 8 := by
    have low := Unlock.flag_high h.guard.frame p
    have stack := h.live.layout.root.2
    have last : initStackPA.toNat + initStackSize ≤ Input.Tail.apPA.toNat := by decide +kernel
    simp only [Span.covers,Bool.and_eq_true,decide_eq_true_eq] at stack
    exact .inr (by omega)
  refine ⟨⟨h.live.stack,h.live.delta,h.live.one,rfl,rfl,h.live.ptr,h.live.limit,
    ⟨h.live.frame.1,release.writes.keep h.live.frame.2 sep⟩,h.live.layout,
    fun ok => release.writes.has (h.live.space ok)⟩,release.word,release.writes,?_⟩
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
  simp only [result,unlocked,Unlock.released,bumped,State.set,RegMap.get,RegMap.set,
    ite_eq_right hk.1,ite_eq_right hk.2]

def panicking (s : State) : State :=
  let q := (s.set 10 (nonePC + 0x21000)).set 10 (nonePC + 0x20d28)
  (q.set 1 (PcRel.upper panicPC failPC)).set 1 (rv_pc% KA.newKernelTable [100])

theorem missRun (one : s.regs.get 19 = 1) (miss : s.regs.get 10 ≠ 1) :
    Early.run entry s (test ++ panic) imageBank = some (failPC,panicking s) ∧ Failed s (panicking s) := by
  have tag : bcond .BNE (s.regs.get 10) 1 = true := by simpa [bcond] using miss
  refine ⟨run_chain (testRun one true tag) ?_,rfl,?_,rfl⟩
  · apply Instruction.link (ops := rv_ops% panic) (by kernel_rfl)
    erw [core 10 (nonePC + 0x21000),core 10 (nonePC + 0x20d28),core 1 (PcRel.upper panicPC failPC)]
    kernel_rfl
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
  simp only [panicking,State.set,RegMap.get,RegMap.set,ite_eq_right hk.1,ite_eq_right hk.2]

end M0.Runtime.Kspace.Table.Advance
