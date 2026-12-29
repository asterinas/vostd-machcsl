import M0.Runtime.Metadata.Snapshot.Code
import M0.Runtime.Metadata.Steps

/-! The two uses of the early allocator in metadata initialization and
frame allocator initialization both take its lock in a0 with a1 = 1.
A zero old value bypasses the spin path. -/
namespace M0.Runtime.Metadata.Snapshot
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation
open PadIntegral (core branch)
open Report (alloc)

def testOpsAt (pc : PAddr) : List Instruction :=
  let p := pc+4
  [⟨p,p+4,.core (.andi 12 12 0xff)⟩,
   ⟨p+4,p+6,.core (.simple (.branch .BNE 12 0 0x8))⟩,
   ⟨p+6,p+8,.jump 0 0xe⟩]

def acquired (s : State) : State := ⟨s.regs.set 12 0,put alloc 4 1 s.mem⟩

theorem takeLockAt (pc : PAddr) (row : Row) {s : State}
    (allocator : s.regs.get 10 = KA.allocator) (one : s.regs.get 11 = 1)
    (flag : Report.Word s.mem alloc 4 0) :
    (Atomic.allocatorUpdate pc row 12 10 11).run s = some (row.npc pc,acquired s) := by
  have accept : (Atomic.allocatorUpdate pc row 12 10 11).accept s.regs = true := by
    change (s.regs.get 10 == KA.allocator && s.regs.get 11 == 1) = true
    rw [allocator,one]
    rfl
  unfold Atomic.Update.run
  rw [ite_eq_left accept]
  change (access alloc 4 (some 1) s.mem).bind _ = _
  rw [write_ok flag]
  rfl

theorem checkAt (pc : PAddr) (s : State) (rest : List Instruction)
    (spin : (pc+16).toNat % 2 = 0 := by decide +kernel)
    (ok : (pc+24).toNat % 2 = 0 := by decide +kernel) :
    Instruction.execute imageBank (pc+4) (acquired s) (testOpsAt pc ++ rest) =
      Instruction.execute imageBank (pc+24) (acquired s) rest := by
  simp only [testOpsAt,List.cons_append,List.nil_append]
  erw [core 12 0,branch (dest := pc+16) false spin (by rfl)
      (by simp only [BitVec.add_assoc]; rfl),
    Steps.jump (pc+24) (by simp only [Bool.false_eq_true,ite_false,BitVec.add_assoc]; rfl) ok]
  unfold acquired
  rw [RegMap.set_set_same]

end M0.Runtime.Metadata.Snapshot
