import M0.Code.Advance
import M0.Runtime.Allocation.OnceMemory

/-! Both acquire loads see the empty Once. The compiled tail call is
entered with the table pointer in a1 and the slice length in a2. -/

namespace M0.Runtime.Allocation
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Runtime.Blocks

set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

def observe (r : RegMap) := (((r.set 10 (PcRel.upper exitPC Atomic.apFlag)).set 12 0).set 11 2).set 10 0

variable {b : BootConfig} {r old : RegMap} {m : Memory}

theorem observeEmpty {allowHigh : Bool} (p : Plan b allowHigh) (h : Empty m) (r : RegMap) :
    program.run b.ram exitPC ⟨r,m⟩ 2 = some (slow,⟨observe r,m⟩) := by
  let s := r.set 10 (PcRel.upper exitPC Atomic.apFlag)
  let t := (s.set 12 0).set 11 2
  have dest : PcRel.upper exitPC Atomic.apFlag +
      BitVec.signExtend 64 (PcRel.lo12 exitPC Atomic.apFlag) = Atomic.apFlag := by decide +kernel
  have eq : program.step b.ram exitPC ⟨r,m⟩ =
      (Act.run (rv_next% exitPC [1]) (rv_next% exitPC [2]) ⟨s,m⟩
        (.load .lb 12 10 (PcRel.lo12 exitPC Atomic.apFlag)) b.ram).bind (suffixRun copyBsp_at76 2 b.ram) := by unfold s; kernel_rfl
  rw [load (op := .lb) (r := s) (d := 12) (rs := 10) (k := (PcRel.lo12 exitPC Atomic.apFlag))
    (va := Atomic.apFlag) (a := flag) dest rfl
    (p.legal Atomic.apFlag 1) h.byte (by decide), Option.bind_some] at eq
  have check : program.step b.ram exitPC ⟨r,m⟩ = some ((rv_pc% KA.copyBsp [81]), ⟨t,m⟩) :=
    eq.trans (by rfl)
  have eq' : program.step b.ram (rv_pc% KA.copyBsp [81]) ⟨t,m⟩ =
      (Act.run (rv_pc% KA.copyBsp [81]) (rv_pc% KA.copyBsp [82]) ⟨t,m⟩
        (.load .lb 10 10 (PcRel.lo12 exitPC Atomic.apFlag)) b.ram).bind (suffixRun copyBsp_at81 1 b.ram) := by kernel_rfl
  rw [load (op := .lb) (r := t) (d := 10) (rs := 10) (k := (PcRel.lo12 exitPC Atomic.apFlag))
    (va := Atomic.apFlag) (a := flag) dest rfl
    (p.legal Atomic.apFlag 1) h.byte (by decide), Option.bind_some] at eq'
  refine first check ?_
  rw [Replay.Program.run,eq']
  rfl

def calledOnce (b : BootConfig) (old r : RegMap) := Stack.tailCall b old (observe r)

theorem onceCall {allowHigh : Bool} (p : Plan b allowHigh) (h : Empty m) (regs : LoopRegs b (b.harts-1) r)
    (slots : Stack.Restores old m) :
    program.run b.ram exitPC ⟨r,m⟩ 3 = some (apOnceStart,⟨calledOnce b old r,m⟩) := by
  have live : LoopRegs b (b.harts-1) (observe r) :=
    ⟨regs.sp, regs.count, regs.tablePtr, regs.size, regs.source, regs.todo, regs.linear,
      regs.slotPtr⟩
  exact transfer (observeEmpty p h r) (first (k := 0) (Stack.multi p live slots) rfl)

def oncePrologue (r : RegMap) :=
  (((r.set 2 (KernelInit.linked.second - 16)).set 13 Atomic.apFlag).set 14 255).set 15 1
def acquiredRegs (r : RegMap) := ((oncePrologue r).set 16 0).set 17 0
def busyRegs (r : RegMap) := (acquiredRegs r).set 17 0

structure OnceArgs (b : BootConfig) (r : RegMap) : Prop where
  link : r.get 1 = resume
  stack : r.get 2 = KernelInit.linked.second
  dst : r.get 10 = cpuLocalStorages
  base : r.get 11 = direct (table b)
  count : r.get 12 = apCount b

theorem callArgs (b : BootConfig) (ra : old.get 1 = resume) (r : RegMap) :
    OnceArgs b (calledOnce b old r) := ⟨ra,rfl,rfl,rfl,rfl⟩

theorem startOnce {allowHigh : Bool} (p : Plan b allowHigh) (args : OnceArgs b r) (ok : Has m onceRA 8) :
    program.step b.ram apOnceStart ⟨r,m⟩ =
      some ((rv_pc% KA.apOnce [5]),⟨oncePrologue r,put onceRA 8 resume m⟩) := by
  have eq : program.step b.ram apOnceStart ⟨r.set 2 KernelInit.linked.second,m⟩ =
      (Act.run (rv_pc% KA.apOnce [1]) (rv_pc% KA.apOnce [2])
        ⟨(r.set 2 KernelInit.linked.second).set 2 (KernelInit.linked.second - 16),m⟩
          (.store .sd 2 1 8) b.ram).bind (suffixRun apOnce_at0 2 b.ram) := by kernel_rfl
  rw [set_known _ _ _ args.stack] at eq
  rw [eq, store (op := .sd) (r := r.set 2 (KernelInit.linked.second - 16))
    (rs := 2) (rt := 1) (k := 8) (va := KernelInit.linked.second - 8) (a := onceRA)
    (by change KernelInit.linked.second - 16 + BitVec.signExtend 64 (8#12) = _; decide +kernel)
    (by rfl) (p.legal (KernelInit.linked.second - 8) 8) ok, Option.bind_some]
  have rest (t : Memory) : suffixRun apOnce_at0 2 b.ram
      ((rv_pc% KA.apOnce [2]), ⟨(r.set 10 cpuLocalStorages).set 2 (KernelInit.linked.second - 16),t⟩) =
      some ((rv_pc% KA.apOnce [5]),⟨oncePrologue (r.set 10 cpuLocalStorages),t⟩) := by kernel_rfl
  change suffixRun apOnce_at0 2 b.ram ((rv_pc% KA.apOnce [2]),
    ⟨r.set 2 (KernelInit.linked.second - 16), put onceRA 8 (r.get 1) m⟩) = _
  rw [set_known _ _ _ args.dst] at rest
  rw [rest,args.link]

theorem onceLock (h : Empty m) (r : RegMap) (bank : RamBank) :
    program.run bank (rv_pc% KA.apOnce [5]) ⟨oncePrologue r,put onceRA 8 resume m⟩ 2 =
      some ((rv_pc% KA.apOnce [31]),⟨busyRegs r,claim m⟩) := by
  have eq : program.step bank (rv_pc% KA.apOnce [5]) ⟨oncePrologue r,put onceRA 8 resume m⟩ =
      (access flag 4 (some 1) (put onceRA 8 resume m)).bind fun q =>
      if q.1 == 0 then some ((rv_pc% KA.apOnce [13]), ⟨acquiredRegs r,q.2⟩) else none := by kernel_rfl
  rw [Replay.Program.run,eq,write_ok (other (a := onceRA) (n := 8) h.zero (by decide +kernel) resume)]
  rfl

end M0.Runtime.Allocation
