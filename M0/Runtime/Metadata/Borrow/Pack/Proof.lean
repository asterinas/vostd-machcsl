import M0.Runtime.Metadata.Borrow.Pack.Spec
import M0.Runtime.Metadata.Borrow.Segment.Steps
import M0.Runtime.Metadata.Borrow.Segment.Subword
import M0.Runtime.Metadata.Borrow.Proof
import Batteries.Tactic.OpenPrivate

/-! The same sequence is inlined at three depths. Only the depth literal
and the low part of the PC-relative call change. -/
namespace M0.Runtime.Metadata.Borrow
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation
open Reserve (Level)

set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

/-- Both repr variants pair a short discriminant with a full address
at the next doubleword. The same frame evidence covers SH and SW. -/
theorem Segment.pair {m : Memory} {x y a : PAddr} {n : Nat} {v : BitVec (8*n)}
    (tag : Has m x n) (payload : Has (put x n v m) y 8) (width : n ≤ 8)
    (adj : y.toNat = x.toNat + 8) :
    let out := put y 8 a (put x n v m)
    Report.Word out x n v ∧ Report.Word out y 8 a ∧ Writes m out x 16 := by
  refine ⟨other (same tag _) ?_ _,same payload _,
    ((Writes.store _ _ _ _).widen (Nat.le_refl _) ?_).trans
      ((Writes.store _ _ _ _).widen ?_ ?_)⟩
  all_goals try unfold apart
  all_goals omega

namespace Pack
open private M0.Runtime.Metadata.Borrow.call from M0.Runtime.Metadata.Borrow.Proof

def lower : Level → BitVec 12
  | .root => 0xfa2
  | .middle => 0xd86
  | .last => 0x100

def ops (l : Level) : List Instruction :=
  let p := Commit.returnPC l
  [⟨p,p+4,.store .sh 2 25 104⟩,
   ⟨p+4,p+6,.store .sd 2 27 112⟩,
   ⟨p+6,p+8,.core (.simple (.addi 10 2 104))⟩,
   ⟨p+8,p+10,.core (.simple (.addi 11 0 (depth l)))⟩,
   ⟨p+10,p+14,.core (.simple (.auipc 1 0xb))⟩,
   ⟨p+14,storePC l,.core (.jalr 1 1 (lower l))⟩]

theorem decoded (l : Level) : (sites l).map Site.instruction = ops l := by
  cases l <;> kernel_rfl

variable {s : State} {a : PAddr}

theorem Ready.tag (h : Ready s a) : Has s.mem (physical (start (s.regs.get 2))) 2 :=
  Segment.narrow (h.space h.layout.2.2.2.2.1) (by decide)

theorem Ready.child (h : Ready s a) :
    Has (put (physical (start (s.regs.get 2))) 2 1 s.mem)
      (physical (Pack.child (s.regs.get 2))) 8 :=
  (h.space h.layout.2.2.2.2.2.1).put _ _ _

theorem run (l : Level) (h : Ready s a) :
    Early.run (Commit.returnPC l) s (sites l) imageBank =
      some (Update.fromReprPC,⟨result s.regs l,saved s a⟩) := by
  apply Instruction.link (decoded l)
  unfold ops
  have tag : Store.sh.value (s.regs.get 25) = 1 := by rw [h.kind]; rfl
  erw [Segment.store (op := .sh) h.layout.1 h.tag 1 rfl tag,
    Segment.store (op := .sd) h.layout.2.1 h.child a rfl h.page,
    PadIntegral.core 10 (start (s.regs.get 2))
      (by simp [Action.compute,computeSimple,applyWord_eq,start]),
    PadIntegral.literal ((depth l).signExtend 64),
    M0.Runtime.Metadata.Borrow.call Update.fromReprPC (by cases l <;> decide +kernel),
    RegMap.set_set_same]
  rfl

theorem filled (h : Ready s a) :
    Report.Word (saved s a) (physical (start (s.regs.get 2))) 2 1 ∧
    PadIntegral.Read imageBank (saved s a) (child (s.regs.get 2)) 8 a ∧
    Writes s.mem (saved s a) (physical (start (s.regs.get 2))) 16 := by
  obtain ⟨tag,page,writes⟩ := Segment.pair (a := a) h.tag h.child
    (by decide) h.layout.2.2.2.2.2.2.1
  exact ⟨tag,⟨h.layout.2.1,page⟩,writes⟩

end Pack
end M0.Runtime.Metadata.Borrow
