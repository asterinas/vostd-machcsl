import M0.Runtime.Allocation.Publish

/-! The caller records the boot CPU identity and the hart count before
entering FrameMeta. Only the low 32 bits of s0 determine these checks. -/

namespace M0.Runtime.Allocation
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Blocks

set_option maxHeartbeats 2800000
set_option maxRecDepth 32768

def current := KA.highPA KA.currentCpu
def num := KA.highPA KA.numCpus
def harts (b : BootConfig) := BitVec.ofNat 32 b.harts
def record (b : BootConfig) (m : Memory) := put num 4 (harts b) (put current 4 0 m)

def currentRegs (r : RegMap) :=
  let s := ((r.set 10 0).set 10 KA.cpuLocal).set 11 (PcRel.upper (rv_pc% KA.ostdInit [44]) KA.cpuLocal)
  let t := ((s.set 12 (PcRel.upper (rv_pc% KA.ostdInit [45]) KA.currentCpu)).set 11 KA.cpuLocal).set 12 KA.currentCpu
  (t.set 12 cpuOff).set 10 KA.currentCpu

def countRegs (b : BootConfig) (r : RegMap) := r.set 10 (BitVec.signExtend 64 (harts b))

def metaRegs (r : RegMap) :=
  let s := r.set 10 (PcRel.upper (rv_pc% KA.ostdInit [65]) KA.numCpus)
  (s.set 1 (PcRel.upper (rv_pc% KA.ostdInit [67]) KA.frameMeta)).set 1 (rv_pc% KA.ostdInit [69])

variable {b : BootConfig} {r : RegMap} {m : Memory}

theorem markCurrent {allowHigh : Bool} (p : Plan b allowHigh) (gp : r.get 3 = KA.cpuLocal) (cell : Has m current 4) :
    program.run b.ram resume ⟨r,m⟩ 3 =
      some ((rv_pc% KA.ostdInit [63]), ⟨currentRegs r,put current 4 0 m⟩) := by
  have status : program.step b.ram resume ⟨r,m⟩ =
      some ((rv_pc% KA.ostdInit [43]),⟨r.set 10 0,m⟩) := by kernel_rfl
  have eq : program.step b.ram (rv_pc% KA.ostdInit [43]) ⟨(r.set 3 KA.cpuLocal).set 10 0,m⟩ =
      some ((rv_pc% KA.ostdInit [50]),⟨currentRegs (r.set 3 KA.cpuLocal),m⟩) := by kernel_rfl
  have write : program.step b.ram (rv_pc% KA.ostdInit [50]) ⟨currentRegs r,m⟩ =
      (Act.run (rv_pc% KA.ostdInit [50]) (rv_pc% KA.ostdInit [51]) ⟨currentRegs r,m⟩
        (.store .sw 10 0 0) b.ram).bind (suffixRun ostdInit_at50 1 b.ram) := by kernel_rfl
  rw [set_known _ _ _ gp] at eq
  refine first status (first eq ?_)
  rw [Replay.Program.run,write, store (op := .sw) (r := currentRegs r) (rs := 10) (rt := 0)
    (k := 0) (va := KA.currentCpu) (a := current) (by rfl) (by rfl)
    (p.legal KA.currentCpu 4) cell, Option.bind_some]
  rfl

theorem Plan.harts_ne {allowHigh : Bool} (p : Plan b allowHigh) : BitVec.signExtend 64 (harts b) ≠ 0 := by
  have low (x : BitVec 32) : BitVec.extractLsb' 0 32 (BitVec.signExtend 64 x) = x := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_extractLsb', Nat.zero_add,BitVec.getLsbD_signExtend,
      hi,show i < 64 by omega, decide_true,ite_true,Bool.true_and]
  intro eq
  have zero := low (harts b)
  rw [eq] at zero
  have := congrArg BitVec.toNat zero
  change 0 = b.harts % 2^32 at this
  rw [Nat.mod_eq_of_lt p.count] at this
  exact Nat.ne_of_gt p.valid.hartsPos this.symm

theorem checkCount {allowHigh : Bool} (p : Plan b allowHigh) (ha : BitVec.extractLsb' 0 32 (r.get 8) = harts b) (m : Memory) :
    program.step b.ram (rv_pc% KA.ostdInit [63]) ⟨r,m⟩ =
      some ((rv_pc% KA.ostdInit [65]),⟨countRegs b r,m⟩) := by
  have eq : program.step b.ram (rv_pc% KA.ostdInit [63]) ⟨r,m⟩ =
      (Act.run (rv_pc% KA.ostdInit [64]) (rv_pc% KA.ostdInit [65])
        ⟨r.set 10 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (r.get 8 + 0#64))),m⟩
        (.core (.simple (.branch .BEQ 10 0 0xd8))) b.ram).bind (suffixRun ostdInit_at63 2 b.ram) := by
    kernel_rfl
  have ok : MachCSL.bcond .BEQ ((countRegs b r).get 10) ((countRegs b r).get 0) = false :=
    beq_eq_false_iff_ne.mpr p.harts_ne
  unfold countRegs at ok
  rw [eq,BitVec.add_zero,ha,branch (pc := (rv_pc% KA.ostdInit [64])) (k := 0xd8) ok]
  rfl

theorem markCount {allowHigh : Bool} (p : Plan b allowHigh) (ha : BitVec.extractLsb' 0 32 (r.get 8) = harts b)
    (cell : Has m num 4) :
    program.step b.ram (rv_pc% KA.ostdInit [65]) ⟨r,m⟩ =
      some (KA.frameMeta,⟨metaRegs r,put num 4 (harts b) m⟩) := by
  let s := r.set 10 (PcRel.upper (rv_pc% KA.ostdInit [65]) KA.numCpus)
  have eq : program.step b.ram (rv_pc% KA.ostdInit [65]) ⟨r,m⟩ =
      (Act.run (rv_pc% KA.ostdInit [66]) (rv_pc% KA.ostdInit [67]) ⟨s,m⟩
        (.store .sw 10 8 (PcRel.lo12 (rv_pc% KA.ostdInit [65]) KA.numCpus)) b.ram).bind (suffixRun ostdInit_at65 2 b.ram) := by unfold s; kernel_rfl
  rw [eq, store (op := .sw) (r := s) (rs := 10) (rt := 8) (k := (PcRel.lo12 (rv_pc% KA.ostdInit [65]) KA.numCpus))
    (va := KA.numCpus) (a := num)
    (by change PcRel.upper (rv_pc% KA.ostdInit [65]) KA.numCpus + BitVec.signExtend 64 (PcRel.lo12 (rv_pc% KA.ostdInit [65]) KA.numCpus) = _; decide +kernel)
    (by rfl) (p.legal KA.numCpus 4) cell, Option.bind_some]
  change suffixRun ostdInit_at65 2 b.ram ((rv_pc% KA.ostdInit [67]),
    ⟨s,put num 4 (BitVec.extractLsb' 0 32 (r.get 8)) m⟩) = _
  rw [ha]
  rfl

theorem resumeRun {allowHigh : Bool} (p : Plan b allowHigh) (gp : r.get 3 = KA.cpuLocal)
    (ha : BitVec.extractLsb' 0 32 (r.get 8) = harts b)
    (cpu : Has m current 4) (number : Has m num 4) :
    program.run b.ram resume ⟨r,m⟩ 5 =
      some (KA.frameMeta,⟨metaRegs (countRegs b (currentRegs r)),record b m⟩) :=
  transfer (markCurrent p gp cpu) (first (checkCount p (r := currentRegs r) ha _)
    (first (k := 0) (markCount p (r := countRegs b (currentRegs r)) ha (number.put _ _ _)) rfl))

end M0.Runtime.Allocation
