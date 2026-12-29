import M0.Runtime.Metadata.Scan.Frame

/-! The two copies of the subtraction code use the same unsigned
minimum and maximum. The second copy indexes one record ahead and
jumps backwards to the shared emptiness tests. -/
namespace M0.Runtime.Metadata.Scan.Clamp
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Borrow
open FrameMeta (metaSP)
open PadIntegral (Read load move branch)
open M0.Early.Instruction (execute)

set_option maxRecDepth 65536
set_option maxHeartbeats 1400000

def pc (again : Bool) := if again then againPC else freshPC
def endPC (again : Bool) := freshPC + if again then 40 else 26
def readHi (again : Bool) := if again then nextEnd else readEnd
def readLo (again : Bool) := if again then nextStart else readStart
def minHi (again : Bool) := if again then minEnd else clampEnd
def maxLo (again : Bool) := if again then maxStart else clampStart
def hiOff (again : Bool) : BitVec 12 := if again then 24 else 8
def loOff (again : Bool) : BitVec 12 := if again then 16 else 0
def sites (again : Bool) := readHi again ++ minHi again ++ (readLo again ++ maxLo again)

def hiOps (again : Bool) : List Instruction :=
  let p := pc again
  [⟨p+4,p+6,.load .ld 10 14 (hiOff again)⟩,
   ⟨p+6,p+8,.core (.simple (.add 15 0 10))⟩,
   ⟨p+8,p+12,.core (.simple (.branch .BLTU 10 26 6))⟩]

def loOps (again : Bool) : List Instruction :=
  let p := pc again
  [⟨p+14,p+18,.load .ld 17 14 (loOff again)⟩,
   ⟨p+18,p+20,.core (.simple (.add 13 0 17))⟩,
   ⟨p+20,p+24,.core (.simple (.branch .BLTU 25 17 (if again then 0x1fe0 else 6)))⟩]

theorem hiDecoded (again : Bool) : (readHi again).map Site.instruction = hiOps again :=
  by cases again <;> kernel_rfl

theorem loDecoded (again : Bool) : (readLo again).map Site.instruction = loOps again :=
  by cases again <;> kernel_rfl

def upper (m : Model) (k : Pool) (r : RegMap) :=
  (r.set 10 (m.used k).hi).set 15 (m.left k).hi

def result (m : Model) (k : Pool) (r : RegMap) :=
  ((upper m k r).set 17 (m.used k).lo).set 13 (m.right k).lo

variable {m : Model} {s : State} {k : Pool} {again : Bool}

theorem high (h : Inputs m s.mem)
    (base : s.regs.get 26 = m.d.base)
    (ptr : s.regs.get 14 + (hiOff again).signExtend 64 = k.index+8) :
    Route (readHi again ++ minHi again) (pc again+4) s (pc again+14)
      ⟨upper m k s.regs,s.mem⟩ := by
  let val := (m.used k).hi
  let r := (s.regs.set 10 val).set 15 val
  have cond : bcond .BLTU (r.get 10) (r.get 26) = val.ult m.d.base := by
    change val.ult (s.regs.get 26) = _
    rw [base]
  have read : Early.run (pc again+4) s (readHi again) imageBank =
      some ((if val.ult m.d.base then pc again+14 else pc again+12),⟨r,s.mem⟩) := by
    apply Instruction.link (hiDecoded again)
    unfold hiOps
    erw [load (op := .ld) (x := val) (h.stop k) ptr,move val,
      branch (dest := pc again+14) (val.ult m.d.base)
        (by cases again <;> decide +kernel) (by exact cond) (by rw [BitVec.add_assoc]; rfl)]
    rfl
  dsimp only [upper,Model.left]
  by_cases short : val.ult m.d.base = true
  · erw [ite_eq_left short] at read ⊢
    exact (Route.exactRun read).left _
  erw [ite_eq_right short] at read ⊢
  have extra : Early.run (pc again+12) ⟨r,s.mem⟩ (minHi again) imageBank =
      some (pc again+14,⟨r.set 15 m.d.base,s.mem⟩) := by
    have saved : r.get 26 = m.d.base := base
    let op : Instruction := ⟨pc again+12,pc again+14,.core (.simple (.add 15 0 26))⟩
    have dec : (minHi again).map Site.instruction = [op] :=
      by unfold op; cases again <;> intros <;> kernel_rfl
    apply Instruction.link dec
    unfold op
    erw [move m.d.base (by exact saved)]
    rfl
  unfold r at extra
  rw [RegMap.set_set_same] at extra
  exact (Route.exactRun read).append (.exactRun extra)

theorem low (h : Inputs m s.mem)
    (stop : s.regs.get 25 = m.d.stop)
    (ptr : s.regs.get 14 + (loOff again).signExtend 64 = k.index) :
    Route (readLo again ++ maxLo again) (pc again+14) s (endPC again)
      ⟨(s.regs.set 17 (m.used k).lo).set 13 (m.right k).lo,s.mem⟩ := by
  let val := (m.used k).lo
  let r := (s.regs.set 17 val).set 13 val
  have cond : bcond .BLTU (r.get 25) (r.get 17) = m.d.stop.ult val := by
    change (s.regs.get 25).ult val = _
    rw [stop]
  have read : Early.run (pc again+14) s (readLo again) imageBank =
      some ((if m.d.stop.ult val then endPC again else pc again+24),⟨r,s.mem⟩) := by
    apply Instruction.link (loDecoded again)
    unfold loOps
    erw [load (op := .ld) (x := val) (h.start k) ptr,move val,
      branch (dest := endPC again) (m.d.stop.ult val)
        (by cases again <;> decide +kernel) (by exact cond) (by cases again <;> kernel_rfl)]
    rfl
  dsimp only [Model.right]
  by_cases short : m.d.stop.ult val = true
  · erw [ite_eq_left short] at read ⊢
    exact (Route.exactRun read).left _
  erw [ite_eq_right short] at read ⊢
  have extra : Early.run (pc again+24) ⟨r,s.mem⟩ (maxLo again) imageBank =
      some (endPC again,⟨r.set 13 m.d.stop,s.mem⟩) := by
    have saved : r.get 25 = m.d.stop := stop
    let tail : List Instruction := if again then
        [⟨pc again+26,pc again+28,.jump 0 0x1fffda⟩] else []
    let ops : List Instruction := ⟨pc again+24,pc again+26,.core (.simple (.add 13 0 25))⟩ :: tail
    have dec : (maxLo again).map Site.instruction = ops :=
      by unfold ops tail; cases again <;> intros <;> kernel_rfl
    apply Instruction.link dec
    unfold ops
    erw [move m.d.stop (by exact saved)]
    unfold tail
    cases again <;> intros <;> kernel_rfl
  unfold r at extra
  rw [RegMap.set_set_same] at extra
  exact (Route.exactRun read).append (.exactRun extra)

theorem run (h : Inputs m s.mem) (base : s.regs.get 26 = m.d.base)
    (stop : s.regs.get 25 = m.d.stop)
    (hi : s.regs.get 14 + (hiOff again).signExtend 64 = k.index+8)
    (lo : s.regs.get 14 + (loOff again).signExtend 64 = k.index) :
    Route (sites again) (pc again+4) s (endPC again) ⟨result m k s.regs,s.mem⟩ :=
  (high h base hi).append (low (s := ⟨upper m k s.regs,s.mem⟩) h stop lo)

end M0.Runtime.Metadata.Scan.Clamp
