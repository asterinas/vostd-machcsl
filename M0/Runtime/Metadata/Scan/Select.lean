import M0.Code.Advance
import M0.Runtime.Metadata.Scan.Frame

/-! Both visits use the same tests. A nonempty left difference wins
even when the right difference is also nonempty. -/
namespace M0.Runtime.Metadata.Scan
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Borrow
open PadIntegral (branch literal move)

set_option maxRecDepth 65536
set_option maxHeartbeats 1050000

def leftTestOps : List Instruction :=
  let p := testPC
  [⟨p,p+4,.core (.simple (.branch .BLTU 17 15 0x94))⟩]

theorem leftTestDecoded : leftTest.map Site.instruction = leftTestOps := by kernel_rfl

def rightTestOps : List Instruction :=
  let p := rv_next% testPC [1]
  [⟨p,p+4,.core (.simple (.branch .BLTU 13 10 0x98))⟩]

theorem rightTestDecoded : rightTest.map Site.instruction = rightTestOps := by kernel_rfl

def endTestOps : List Instruction :=
  let p := againPC
  [⟨p,p+4,.core (.simple (.branch .BEQ 16 22 0x1e0))⟩]

theorem endTestDecoded : endTest.map Site.instruction = endTestOps := by kernel_rfl

def chooseLeftOps : List Instruction :=
  let p := choosePC
  [⟨p,p+2,.core (.simple (.addi 23 0 0x1))⟩,
   ⟨p+2,p+4,.core (.simple (.add 11 0 17))⟩,
   ⟨p+4,p+6,.core (.simple (.add 12 0 15))⟩,
   ⟨p+6,p+8,.jump 0 0x8⟩]

theorem chooseLeftDecoded : chooseLeft.map Site.instruction = chooseLeftOps := by kernel_rfl

def chooseRightOps : List Instruction :=
  let p := rv_next% choosePC [4]
  [⟨p,p+2,.core (.simple (.addi 23 0 0x2))⟩,
   ⟨p+2,p+4,.core (.simple (.add 11 0 13))⟩,
   ⟨p+4,p+6,.core (.simple (.add 12 0 10))⟩]

theorem chooseRightDecoded : chooseRight.map Site.instruction = chooseRightOps := by kernel_rfl

def selected (m : Model) (i : Item) (s : State) : State :=
  ⟨((s.regs.set 23 i.side.index).set 11 (m.piece i).lo).set 12 (m.piece i).hi,s.mem⟩

variable {m : Model} {s : State} {k : Pool} {i : Item}

theorem leftRun (h : Pair m k s) :
    Early.run testPC s leftTest imageBank =
      some (if (m.left k).nonempty then choosePC else (rv_next% testPC [1]),s) := by
  have cond : bcond .BLTU (s.regs.get 17) (s.regs.get 15) = (m.left k).nonempty := by
    rw [h.firstStart,h.firstStop]
    rfl
  apply Instruction.link leftTestDecoded
  unfold leftTestOps
  erw [branch (dest := choosePC) _ (by decide +kernel) cond (by kernel_rfl)]
  rfl

theorem rightRun (h : Pair m k s) :
    Early.run (rv_next% testPC [1]) s rightTest imageBank =
      some (if (m.right k).nonempty then (rv_next% choosePC [4]) else againPC,s) := by
  have cond : bcond .BLTU (s.regs.get 13) (s.regs.get 10) = (m.right k).nonempty := by
    rw [h.lastStart,h.lastStop]
    rfl
  apply Instruction.link rightTestDecoded
  unfold rightTestOps
  erw [branch (dest := (rv_next% choosePC [4])) _ (by decide +kernel) cond (by kernel_rfl)]
  rfl

theorem endRun (h : Pair m k s) :
    Early.run againPC s endTest imageBank =
      some (if k = .high then exhaustedPC else (rv_next% againPC [1]),s) := by
  have cond : bcond .BEQ (s.regs.get 16) (s.regs.get 22) = decide (k = .high) := by
    rw [h.count,h.last]
    cases k <;> decide +kernel
  apply Instruction.link endTestDecoded
  unfold endTestOps
  erw [branch (dest := exhaustedPC) _ (by decide +kernel) cond (by kernel_rfl)]
  cases k <;> rfl

private theorem left (h : Pair m k s) :
    Early.run choosePC s chooseLeft imageBank = some (savePC,selected m ⟨k,.left⟩ s) := by
  apply Instruction.link chooseLeftDecoded
  unfold chooseLeftOps
  erw [literal 1,move (m.left k).lo (by exact h.firstStart),
    move (m.left k).hi (by exact h.firstStop),Steps.jump savePC]
  rfl

private theorem right (h : Pair m k s) :
    Early.run (rv_next% choosePC [4]) s chooseRight imageBank = some (savePC,selected m ⟨k,.right⟩ s) := by
  apply Instruction.link chooseRightDecoded
  unfold chooseRightOps
  erw [literal 2,move (m.right k).lo (by exact h.lastStart),
    move (m.right k).hi (by exact h.lastStop)]
  rfl

theorem choose (h : Pair m k s) (hit : m.select k = some i) :
    Route (tests ++ select) testPC s savePC (selected m i s) ∧
    Progress s (selected m i s) ∧ Choice m i (selected m i s) := by
  obtain ⟨pool,valid⟩ := Model.found hit
  subst k
  refine ⟨?_,⟨.refl ..,rfl,rfl,rfl⟩,
    ⟨⟨h.sp,h.pools,h.buffer,h.cap,h.first,h.last⟩,h.base,h.stop,
      h.firstStart,h.firstStop,h.lastStart,h.lastStop,h.ptr,h.count⟩,rfl,rfl,rfl,valid⟩
  have l := leftRun h
  have r := rightRun h
  cases i with
  | mk k side =>
    change m.select k = some ⟨k,side⟩ at hit
    unfold Model.select at hit
    split at hit
    · rename_i take
      cases Option.some.inj hit
      rw [ite_eq_left take] at l
      exact ((Route.exactRun l).left rightTest).append ((Route.exactRun (left h)).left chooseRight)
    rename_i no
    rw [ite_eq_right no] at l
    split at hit
    · rename_i take
      cases Option.some.inj hit
      rw [ite_eq_left take] at r
      exact ((Route.exactRun l).append (.exactRun r)).append
        ((Route.exactRun (right h)).right chooseLeft)
    contradiction

theorem skip (h : Pair m k s) (miss : m.select k = none) :
    Route (tests ++ endTest) testPC s (if k = .high then exhaustedPC else (rv_next% againPC [1])) s := by
  have l := leftRun h
  have r := rightRun h
  unfold Model.select at miss
  split at miss
  · contradiction
  rename_i no
  split at miss
  · contradiction
  rename_i neither
  rw [ite_eq_right no] at l
  rw [ite_eq_right neither] at r
  exact ((Route.exactRun l).append (.exactRun r)).append (.exactRun (endRun h))

end M0.Runtime.Metadata.Scan
