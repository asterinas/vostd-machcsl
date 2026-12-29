import M0.Runtime.Metadata.Borrow.Reserve.Spec
import M0.Runtime.PadIntegral.Steps

namespace M0.Runtime.Metadata.Borrow.Reserve
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation
open PadIntegral (Read branch)
open Report (alloc)

set_option maxRecDepth 65536
set_option maxHeartbeats 1000000

def testOps (l : Level) : List Instruction :=
  let p := request l
  [⟨p,p+4,.load .ld 10 9 Setup.infoOffset⟩,
   ⟨p+4,p+6,.core (.simple (.branch .BEQ 10 0 0x70))⟩]

def inactive : Level → BitVec 13
  | .root => 0x366
  | .middle => 0x15c
  | .last => 0x24e

def checkOps (l : Level) : List Instruction :=
  let p := amoPC l
  [⟨p+4,p+8,.core (.andi 10 10 255)⟩,
   ⟨p+8,p+10,.core (.simple (.branch .BNE 10 0 0x1ff2))⟩,
   ⟨p+10,p+14,.load .ld 10 21 8⟩,
   ⟨p+14,p+18,.core (.simple (.branch .BEQ 10 0 (inactive l)))⟩]

theorem testDecoded (l : Level) : (test l).map Site.instruction = testOps l := by
  cases l <;> kernel_rfl

theorem checkDecoded (l : Level) : (check l).map Site.instruction = checkOps l := by
  cases l <;> kernel_rfl

def acquired (s : State) : State := ⟨s.regs.set 10 0,put alloc 4 1 s.mem⟩
def result (s : State) : State := ⟨s.regs.set 10 1,put alloc 4 1 s.mem⟩

variable {s : State}

theorem enter (l : Level) (h : Ready s) :
    Early.run (request l) s (test l) imageBank = some (amoPC l,s.set 10 0) := by
  have track : Read imageBank s.mem KA.maxPaddr 8 0 :=
    ⟨by decide +kernel,h.untracked⟩
  apply Instruction.link (testDecoded l)
  unfold testOps
  erw [PadIntegral.load (op := .ld) (x := 0) track (by rw [h.info]; rfl),
    branch (dest := amoPC l) true (by cases l <;> decide +kernel) (by rfl)
      (by cases l <;> kernel_rfl)]
  rfl

theorem takeLock (l : Level) (h : Ready s) :
    (lock l).run (s.set 10 0) = some (amoPC l+4,acquired s) := by
  have accept : (lock l).accept (s.set 10 0).regs = true := by
    change (s.regs.get 21 == KA.allocator && s.regs.get 25 == 1) = true
    rw [h.allocator,h.one]
    rfl
  unfold Atomic.Update.run
  rw [ite_eq_left accept]
  change (access alloc 4 (some 1) s.mem).bind _ = _
  rw [write_ok h.free]
  have nextPc : (lock l).target = amoPC l+4 := by cases l <;> kernel_rfl
  rw [nextPc]
  change some (amoPC l+4,State.mk ((s.regs.set 10 0).set 10 0) _) = _
  rw [RegMap.set_set_same]
  rfl

theorem confirm (l : Level) (h : Ready s) :
    Early.run (amoPC l+4) (acquired s) (check l) imageBank =
      some (lowPC l,result s) := by
  have active : Read imageBank (acquired s).mem (KA.allocator+8) 8 1 :=
    ⟨by decide +kernel,other h.active (by decide +kernel) 1⟩
  have addr : ((acquired s).regs.set 10 0).get 21 + BitVec.signExtend 64 8#12 =
      KA.allocator + 8 := congrArg (· + 8) h.allocator
  apply Instruction.link (checkDecoded l)
  unfold checkOps
  erw [PadIntegral.core 10 0,branch (dest := amoPC l - 6) false
      (by cases l <;> decide +kernel) (by rfl) (by cases l <;> kernel_rfl),
    PadIntegral.load (op := .ld) (x := 1) active addr,
    branch (dest := amoPC l+14+(inactive l).signExtend 64) false
      (by cases l <;> decide +kernel) (by rfl) (by rfl)]
  simp only [acquired,result,Instruction.execute,RegMap.set_set_same]
  cases l <;> rfl

theorem postOf (h : Ready s) : Post s (result s) :=
  ⟨rfl,rfl,same ⟨_,h.free⟩ 1,h.allocator,Writes.store ..⟩

end M0.Runtime.Metadata.Borrow.Reserve
