import M0.Certificates.Family.Checks

/-! The iterator can carry several independent offsets. A word is a
constant plus one parameter, modulo 2^64. Comparisons are admitted only
when the ordering holds across the entire interval. -/

namespace M0.Runtime.Reloc.Pattern
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Rust.PostFdt

set_option maxHeartbeats 3800000
set_option maxRecDepth 32768

/-- All three names, including the NUL, occupy eight bytes after
alignment. The code for finding the terminator has three path lengths. -/
inductive Form where
  | one | two | three
  deriving DecidableEq, Repr

def Form.length : Form → Nat
  | .one => 5 | .two => 6 | .three => 7

def Form.blocks : Form → Nat
  | .one => 1112 | .two => 1120 | .three => 1126

def Form.ofLength (n : Nat) : Option Form :=
  match n with
  | 5 => some .one | 6 => some .two | 7 => some .three | _ => none

/-- Variable payloads before the first memory node. All offsets and
remaining lengths are indexed by the same property, so observations
from different cursor positions cannot be interchanged. -/
inductive RootField where
  | compatible | model | poweroff | reboot | platform
  deriving DecidableEq, Repr

/-- Cumulative size difference between the reference layout and
the shortest padded fields with the same cursor alignment. -/
def RootField.bias : RootField → Nat
  | .compatible => 16
  | .model => 32
  | .poweroff => 48
  | .reboot => 64
  | .platform => 88

inductive Axis where
  | fixed | body | names | remaining | negative | digit | second | third | outer | parentLen
  | origin | originalLen | negativeNames
  | payload | tail | tailRoom | prior | priorRoom
  | stringBytes | negativeBytes | stringsEnd | fileSize
  | structOffset | extent | negativeExtent
  | afterField (f : RootField) | roomAfter (f : RootField)
  | negativeRoom (f : RootField) | fieldBytes (f : RootField)
  | unitByte (index : Nat)
  deriving DecidableEq, Repr

def Axis.isAfter : Axis → Bool
  | .afterField _ => true
  | _ => false

/-- No aligned name comparison occurs between the root compatible
and model properties. The other cursors lead to a new node. -/
def Axis.alignedField : Axis → Bool
  | .afterField f => f != .compatible
  | _ => false

def Axis.isRoom : Axis → Bool
  | .roomAfter _ => true
  | _ => false

def Axis.width : Axis → Nat
  | .fixed => 0
  -- The shared root scan also addresses names from an earlier aligned base.
  | .names | .stringsEnd | .fileSize | .structOffset | .extent | .afterField _ | .roomAfter _ => 2^32 - 2048
  | .digit | .second | .third | .unitByte _ => 126
  | _ => 2^32 - 512

structure Params where
  delta : Axis → Nat
  bound : ∀ a, delta a ≤ a.width
  zero : delta .fixed = 0
  aligned : ∀ a, a = .body ∨ a = .names → delta a % 8 = 0
  offsetAligned : delta .structOffset % 8 = 0
  structureEnd : delta .names = delta .structOffset + delta .extent
  oppositeExtent : delta .extent + delta .negativeExtent = 2^32 - 512
  fieldAligned : ∀ f, f ≠ .compatible → delta (.afterField f) % 8 = 0
  fieldEnd : ∀ f, delta .names = delta (.afterField f) + delta (.roomAfter f)
  oppositeRoom : ∀ f, delta (.roomAfter f) + delta (.negativeRoom f) = 2^32 - 512
  opposite : delta .remaining + delta .negative = 2^32 - 512
  oppositeNames : delta .names + delta .negativeNames = 2^32 - 512
  oppositeBytes : delta .stringBytes + delta .negativeBytes = 2^32 - 512
  strings : delta .stringsEnd = delta .names + delta .stringBytes
  fits : delta .stringsEnd ≤ delta .fileSize

structure Word where
  axis : Axis
  low : PAddr
  deriving DecidableEq

namespace Word
def val (x : PAddr) : Word := ⟨.fixed,x⟩
def eval (p : Params) (x : Word) := x.low + BitVec.ofNat 64 (p.delta x.axis)
def top (x : Word) := x.low.toNat + x.axis.width
def safe (x : Word) := decide (x.top < 2^64)
def shift (x : Word) (k : PAddr) := { x with low := x.low + k }
def complement : Axis → Axis
  | .names => .negativeNames
  | .stringBytes => .negativeBytes
  | .extent => .negativeExtent
  | .roomAfter f => .negativeRoom f
  | _ => .negative
def neg (x : Word) := Word.mk (complement x.axis) (-x.low - (2^32-512))

variable (p : Params) (x y : Word) (v : PAddr)

@[simp] theorem const_eval : (val v).eval p = v := by simp [eval,val,p.zero]
theorem shift_eval : (x.shift v).eval p = x.eval p + v := by
  simp only [eval,shift,BitVec.add_assoc,BitVec.add_comm v]

theorem neg_eval (h : x.axis = .remaining ∨ x.axis = .names ∨ x.axis = .stringBytes ∨ x.axis = .extent ∨ x.axis.isRoom = true) : x.neg.eval p = -x.eval p := by
  have eq : p.delta x.axis + p.delta (complement x.axis) = 2^32 - 512 := by
    rcases h with a | a | a | a | a <;> try rw [a]
    · exact p.opposite
    · exact p.oppositeNames
    · exact p.oppositeBytes
    · exact p.oppositeExtent
    · cases e : x.axis <;> simp [e,Axis.isRoom] at a
      exact p.oppositeRoom _
  have hsum := congrArg (BitVec.ofNat 64) eq
  rw [BitVec.ofNat_add] at hsum
  change _ = (2^32 - 512 : PAddr) at hsum
  simp only [eval,neg,← hsum]
  rw [BitVec.sub_eq_add_neg,BitVec.neg_add,BitVec.neg_add]
  simp only [BitVec.add_assoc,BitVec.sub_add_cancel,BitVec.sub_eq_add_neg (x := -x.low)]

theorem nat (hx : x.safe = true) : (x.eval p).toNat = x.low.toNat + p.delta x.axis := by
  rw [safe,decide_eq_true_eq,top] at hx
  have h := p.bound x.axis
  rw [eval,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]

theorem residue (hx : x.axis = .body ∨ x.axis = .names ∨ x.axis = .structOffset ∨ x.axis.alignedField = true) :
    (x.eval p).toNat % 8 = x.low.toNat % 8 := by
  have aligned : p.delta x.axis % 8 = 0 := by
    rcases hx with h | h | h | h
    · exact p.aligned _ (.inl h)
    · exact p.aligned _ (.inr h)
    · rw [h,p.offsetAligned]
    cases e : x.axis <;> simp [e,Axis.alignedField] at h
    exact p.fieldAligned _ h
  rw [eval,BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),
    BitVec.toNat_ofNat,Nat.add_mod,Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),
    aligned,Nat.add_zero,Nat.mod_mod]

theorem align (hx : x.axis = .body ∨ x.axis = .names ∨ x.axis = .structOffset ∨ x.axis.alignedField = true) :
    x.eval p &&& (-8) = (Word.mk x.axis (x.low &&& (-8))).eval p := by
  rw [Value.low,Value.low,x.residue p hx]
  simp only [eval,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.add_comm (BitVec.ofNat 64 (p.delta x.axis))]

/-- The DTB can end at the last string or contain trailing space. Only
a non-strict bound is justified if the two constant parts coincide. -/
def coversEnd (a b : Word) : Prop :=
  a.axis = .fileSize ∧ (b.axis = .stringsEnd ∨ b.axis = .names) ∧
  a.safe = true ∧ b.safe = true ∧ b.low.toNat ≤ a.low.toNat

instance (a b : Word) : Decidable (coversEnd a b) := by unfold coversEnd; infer_instance

theorem end_le (h : coversEnd x y) : (y.eval p).toNat ≤ (x.eval p).toNat := by
  obtain ⟨a,b,sa,sb,base⟩ := h
  rw [nat p _ sb,nat p _ sa,a]
  have := p.strings
  have := p.fits
  rcases b with e | e <;> rw [e] <;> omega

def smaller (a b : Word) : Bool :=
  a.safe && b.safe && (decide (a.top < b.low.toNat) ||
    (decide (a.axis = b.axis) && decide (a.low.toNat < b.low.toNat)))

theorem lt (h : smaller x y = true) : (x.eval p).toNat < (y.eval p).toNat := by
  simp only [smaller,Bool.and_eq_true,Bool.or_eq_true] at h
  rw [x.nat p h.1.1,y.nat p h.1.2]
  rcases h.2 with a | ⟨e,b⟩
  · have small : x.top < y.low.toNat := of_decide_eq_true a
    unfold top at small
    have := p.bound x.axis; omega
  have eq : x.axis = y.axis := of_decide_eq_true e
  have order : x.low.toNat < y.low.toNat := of_decide_eq_true b
  rw [eq]; omega

def cmp (x y : Word) : Option Ordering :=
  if x = y then some .eq else
  if smaller x y then some .lt else
  if smaller y x then some .gt else none

theorem cmp_ok {o : Ordering} (h : cmp x y = some o) :
    compare (x.eval p).toNat (y.eval p).toNat = o := by
  unfold cmp at h
  split at h
  · rename_i eq
    cases h
    simp [eq]
  split at h
  · rename_i a
    cases h
    exact Nat.compare_eq_lt.mpr (lt p _ _ a)
  split at h
  · rename_i a
    cases h
    exact Nat.compare_eq_gt.mpr (lt p _ _ a)
  contradiction

end Word
end M0.Runtime.Reloc.Pattern
