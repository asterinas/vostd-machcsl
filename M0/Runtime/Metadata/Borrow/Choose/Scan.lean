import M0.Code.Advance
import M0.Runtime.Metadata.Borrow.Choose.Spec
import M0.Runtime.Metadata.Borrow.Segment.Arithmetic

/-! A shared seven-instruction sequence reads a cursor, rejects overflow,
and computes the final byte of a one-page allocation. The root variant
uses a2/a3 for the temporary registers, the others use a1/a2. -/
namespace M0.Runtime.Metadata.Borrow.Choose
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare M0.Allocator
open Allocation (imageBank)
open Reserve (Level lowPC)
open PadIntegral (Read core branch)
open M0.Early.Instruction (execute)

set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

def startPC (l : Level) : Lane → PAddr
  | .low => lowPC l
  | .high => highPC l

def overflow : Level → PAddr
  | .root => (rv_next% failurePC [28])
  | .middle => (rv_next% failurePC [32])
  | .last => (rv_next% failurePC [36])

def rel (fromPC toPC : PAddr) : BitVec 13 := (toPC - fromPC).setWidth 13

def wide (l : Level) := l == .root
def limitReg (w : Bool) : Reg := if w then 12 else 11
def endReg (w : Bool) : Reg := if w then 13 else 12

def scanOps (p : PAddr) (k : Lane) (w : Bool) (jump : BitVec 13) : List Instruction :=
  [⟨p,p+4,.load .ld 10 21 (tailOff k)⟩,
   ⟨p+4,p+6,.core (.simple (.lui 11 0xfffff))⟩,
   ⟨p+6,p+10,.core (.simple (.branch .BLTU 11 10 jump))⟩,
   ⟨p+10,p+14,.load .ld (limitReg w) 21 (endOff k)⟩,
   ⟨p+14,p+16,.load .ld (endReg w) 2 96⟩,
   ⟨p+16,p+18,.core (.simple (.add 10 10 (endReg w)))⟩,
   ⟨p+18,p+20,.core (.or (endReg w) (endReg w) 10)⟩]

def scanned (r : RegMap) (c : Cursor) (w : Bool) :=
  let a := (r.set 10 c.tail).set 11 0xfffffffffffff000
  let b := (a.set (limitReg w) c.limit).set (endReg w) 4095
  (b.set 10 (c.tail+4095)).set (endReg w) (c.tail+4095)

structure CanTest (s : State) (k : Lane) (c : Cursor) : Prop where
  alloc : s.regs.get 21 = KA.allocator
  pad : Read imageBank s.mem (s.regs.get 2+96) 8 4095
  range : Range s.mem k c

variable {s : State} {c : Cursor} {k : Lane}

private theorem executeScan (h : CanTest s k c) (p : PAddr) (w : Bool) (jump : BitVec 13)
    (even : (p+6+jump.signExtend 64).toNat % 2 = 0) :
    execute imageBank p s (scanOps p k w jump) =
      some (p+20,⟨scanned s.regs c w,s.mem⟩) := by
  have ta : s.regs.get 21 + (tailOff k).signExtend 64 = cell k := by rw [h.alloc]; rfl
  have bo : ((s.regs.set 10 c.tail).set 11 0xfffffffffffff000).get 21 +
      (endOff k).signExtend 64 = bound k := congrArg (· + (endOff k).signExtend 64) h.alloc
  unfold scanOps
  erw [PadIntegral.load (op := .ld) (x := c.tail) h.range.first ta,
    core 11 0xfffffffffffff000,branch false even (by exact h.range.aligned.below) (by rfl)]
  cases w <;>
    erw [PadIntegral.load (op := .ld) (x := c.limit) h.range.stop bo,
      PadIntegral.load (op := .ld) (x := 4095) h.pad,
      Segment.add (c.tail+4095),core _ (4095 ||| (c.tail + 4095)) (by
        simp only [Action.compute,checkedWrite,applyWord_eq]; rfl),h.range.aligned.bits] <;> rfl

theorem scan (l : Level) (h : CanTest s k c) :
    Early.run (startPC l k) s ((checks l k).take 7) imageBank =
      some (startPC l k+20,⟨scanned s.regs c (wide l),s.mem⟩) := by
  apply Instruction.link (ops := scanOps (startPC l k) k (wide l)
    (rel (startPC l k+6) (overflow l))) (by cases l <;> cases k <;> kernel_rfl)
  exact executeScan h _ _ _ (by cases l <;> cases k <;> decide +kernel)

theorem Keeps.refl (r : RegMap) : Keeps r r := fun _ _ => rfl

theorem Keeps.trans {r t u : RegMap} (first : Keeps r t) (second : Keeps t u) : Keeps r u :=
  fun i hi => (second i hi).trans (first i hi)

theorem Keeps.set {r t : RegMap} (h : Keeps r t) (d : Reg) (x : PAddr)
    (hd : d ∈ ([10,11,12,13] : List Reg) := by decide) : Keeps r (t.set d x) := by
  intro i hi
  have ne : i ≠ d := fun eq => hi (eq.symm ▸ hd)
  exact Eq.trans (show (t.set d x).get i = t.get i by
    simp only [RegMap.get,RegMap.set,ite_eq_right ne]) (h i hi)

theorem stable (r : RegMap) (c : Cursor) (w : Bool) : Keeps r (scanned r c w) := by
  have a : limitReg w ∈ ([10,11,12,13] : List Reg) := by cases w <;> decide
  have b : endReg w ∈ ([10,11,12,13] : List Reg) := by cases w <;> decide
  exact ((((((Keeps.refl r).set 10 c.tail).set 11 _).set _ _ a).set _ _ b).set 10 _).set _ _ b

end M0.Runtime.Metadata.Borrow.Choose
