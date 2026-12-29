import M0.Code.Advance
import M0.Runtime.Metadata.Borrow.Acquire.Spec
import M0.Runtime.Metadata.Borrow.Segment.Arithmetic

/-! Execute the uncontended branch of the lock and the two checks
before lazy initialization. The locked word is the only modification. -/
namespace M0.Runtime.Metadata.Borrow.Acquire
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation
open M0.Early.Instruction (execute)
open PadIntegral (core move branch)

set_option maxHeartbeats 1200000
set_option maxRecDepth 32768

theorem prepare (s : State) :
    Early.run guardReturn s setup imageBank = some (amoPC,⟨prepared s.regs,s.mem⟩) := by
  kernel_rfl

theorem acquireRun {s : State} (h : Ready s) :
    acquire.run ⟨prepared s.regs,s.mem⟩ =
      some ((rv_next% amoPC [1]),⟨(prepared s.regs).set 12 0,put lockPA 4 1 s.mem⟩) := by
  have accepts : acquire.accept (prepared s.regs) = true := by kernel_rfl
  unfold Atomic.Update.run
  rw [ite_eq_left accepts]
  change (access lockPA 4 (some 1) s.mem).bind _ = _
  rw [write_ok h.lock]
  rfl

theorem acquired (r : RegMap) (m : Memory) :
    Early.run (rv_next% amoPC [1]) ⟨(prepared r).set 12 0,m⟩ test imageBank =
      some (checkPC,⟨((prepared r).set 12 0).set 12 0,m⟩) := by
  kernel_rfl

def ops : List Instruction :=
  let p := checkPC
  [⟨p+8,p+10,.core (.simple (.add 10 0 3))⟩,
   ⟨p+10,p+14,.core (.simple (.auipc 11 (PcRel.hi20 (p+10) KA.cpuLocal)))⟩,
   ⟨p+14,p+18,.core (.simple (.auipc 12 (PcRel.hi20 (p+14) KA.bootDismissed)))⟩,
   ⟨p+18,p+22,.core (.simple (.addi 11 11 (PcRel.lo12 (p+10) KA.cpuLocal)))⟩,
   ⟨p+22,p+26,.core (.simple (.addi 12 12 (PcRel.lo12 (p+14) KA.bootDismissed)))⟩,
   ⟨p+26,p+28,.core (.simple (.sub 12 12 11))⟩,
   ⟨p+28,p+30,.core (.simple (.add 10 10 12))⟩,
   ⟨p+30,p+34,.load .lbu 10 10 0⟩,
   ⟨p+34,p+36,.core (.simple (.branch .BNE 10 0 0x98))⟩,
   ⟨p+36,p+40,.load .ld 10 18 16⟩,
   ⟨p+40,p+42,.core (.simple (.branch .BEQ 10 0 0x96))⟩]

theorem linked : inspect.map Site.instruction = ops := by kernel_rfl

variable {s : State}

private theorem noTable (h : Ready s) : Report.Word (put lockPA 4 1 s.mem) tagPA 8 0 :=
  Allocation.other h.empty (by decide +kernel) _

theorem inspectRun (h : Ready s) :
    Early.run (rv_next% checkPC [3]) ⟨checked s.regs,put lockPA 4 1 s.mem⟩ inspect imageBank =
      some (initPC,⟨result s.regs,put lockPA 4 1 s.mem⟩) := by
  apply Instruction.link linked
  unfold ops
  erw [move (s.regs.get 3),core 11 (PcRel.upper (rv_next% checkPC [4]) KA.cpuLocal),core 12 (PcRel.upper (rv_next% checkPC [5]) KA.bootDismissed),
    core 11 KA.cpuLocal, core 12 KA.bootDismissed,core 12 (KA.bootDismissed - KA.cpuLocal),
    Segment.add (dismissed s.regs)]
  have addr : (addressed (checked s.regs)).get 10 + BitVec.signExtend 64 0#12 =
      dismissed s.regs := by
    change dismissed s.regs + 0 = _
    exact BitVec.add_zero _
  have active := Allocation.other h.active h.sep 1
  have ok : legal (table+16) 8 imageBank = true := by decide +kernel
  have tag : ((addressed (checked s.regs)).set 10 0).get 18 + BitVec.signExtend 64 16#12 =
      table+16 := by rfl
  erw [PadIntegral.load (op := .lbu) (x := 0) ⟨h.covered,active⟩ addr,
    branch (dest := (rv_next% checkPC [11])+0x98) false (by decide +kernel) (by rfl) (by rfl),
    PadIntegral.load (op := .ld) (x := 0) ⟨ok,noTable h⟩ tag,
    branch (dest := initPC) true (by decide +kernel) (by rfl) (by kernel_rfl)]
  rfl

theorem postOf (h : Ready s) :
    Post s ⟨result s.regs,put lockPA 4 1 s.mem⟩ :=
  ⟨rfl,rfl,Allocation.same ⟨0,h.lock⟩ 1,noTable h,Writes.store _ _ _ _⟩

end M0.Runtime.Metadata.Borrow.Acquire
