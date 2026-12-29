import M0.Runtime.Reloc.Run

/-! The recursive search for /chosen can descend below the first stack
span. Keep the caller's save slots separate. The concrete machine still
accesses exactly one span per instruction, even when a symbolic frame
straddles the split. -/
namespace M0.Runtime
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped

@[instance_reducible] def Stack.Window.whole : Stack.Window :=
  ⟨0x10000,Input.Tail.deepSize + initStackSize,by decide +kernel,by decide,by decide⟩

namespace Reloc.Split
open Input.Tail

local instance : Stack.Window := Stack.Window.whole

set_option maxHeartbeats 1800000
set_option maxRecDepth 16384

def join (lo hi : Bytes) : Bytes :=
  fun j => if j < deepSize then lo j else hi (j - deepSize)

def upper (st : Bytes) : Bytes := fun j => st (deepSize + j)

-- Values beyond a span are never accessed. Keep their initial values so
-- extensional equality of the entire stack function holds at entry.
def lower (lo st : Bytes) : Bytes := fun j => if j < deepSize then st j else lo j

@[simp] theorem upper_join (lo hi : Bytes) : upper (join lo hi) = hi := by
  funext j
  simp [upper,join,show ¬ deepSize + j < deepSize by omega]

@[simp] theorem lower_join (lo hi : Bytes) : lower lo (join lo hi) = lo := by
  funext j
  by_cases h : j < deepSize <;> simp [lower,join,h]

theorem read_upper (st : Bytes) (j n : Nat) :
    read (upper st) j n = read st (deepSize+j) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Early.read,Early.read,ih,upper,Nat.add_assoc]

private theorem read_lower (lo st : Bytes) (j n : Nat) (bound : j+n ≤ deepSize) :
    read (lower lo st) j n = read st j n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Early.read,Early.read,ih (by omega),lower,ite_eq_left (by omega)]

private theorem put_upper (lo st : Bytes) (j n : Nat) (v : Option (BitVec (8*n))) :
    upper (effect st (deepSize+j) n v) = effect (upper st) j n v ∧
    lower lo (effect st (deepSize+j) n v) = lower lo st := by
  cases v with
  | none => exact ⟨rfl,rfl⟩
  | some v =>
    constructor <;> funext i
    · simp [upper,effect,write,Nat.add_assoc,Nat.add_sub_add_left]
    simp only [lower,effect,write]
    split
    · rw [ite_eq_right (by omega)]
    rfl

private theorem put_lower (lo st : Bytes) (j n : Nat) (v : Option (BitVec (8*n)))
    (bound : j+n ≤ deepSize) :
    lower lo (effect st j n v) = effect (lower lo st) j n v ∧
    upper (effect st j n v) = upper st := by
  cases v with
  | none => exact ⟨rfl,rfl⟩
  | some v =>
    constructor <;> funext i
    · simp only [lower,effect,write]
      split <;> split <;> first | rfl | omega
    simp only [upper,effect,write]
    rw [ite_eq_right (by omega)]

def spans (mid tail : Memory) (lo st : Bytes) : Memory :=
  ⟨initStackPA,initStackSize,upper st⟩ :: (mid ++ ⟨deepPA,deepSize,lower lo st⟩ :: tail)

private theorem access_low (mid tail : Memory) {a : PAddr} {n : Nat} (v : Option (BitVec (8*n)))
    (skip : ∀ s ∈ mid, a.toNat < s.base.toNat)
    (st : Bytes) (hit : (Span.mk deepPA deepSize st).covers a n = true) :
    access a n v (mid ++ ⟨deepPA,deepSize,st⟩ :: tail) =
      some (read st (a.toNat - deepPA.toNat) n,
        mid ++ ⟨deepPA,deepSize,effect st (a.toNat - deepPA.toNat) n v⟩ :: tail) := by
  induction mid with
  | nil =>
    rw [List.nil_append,access,ite_eq_left hit]
    cases v <;> rfl
  | cons s mid ih =>
    have miss : ¬ s.covers a n = true := by
      simp [Span.covers,Nat.not_le.mpr (skip s List.mem_cons_self)]
    rw [List.cons_append,access,ite_eq_right miss,ih (fun t h => skip t (List.mem_cons_of_mem _ h))]
    rfl

theorem transfer (mid tail : Memory) (lo st : Bytes) (a : PAddr)
    (n : Nat) (v : Option (BitVec (8*n)))
    (after : ∀ s ∈ mid, initStackPA.toNat ≤ s.base.toNat)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8)
    (legal : Early.legal a n Stack.localBank = true) (hit : inStack a n = true) :
    access (physical a) n v (spans mid tail lo st) =
      some (read st (offset a) n,spans mid tail lo (effect st (offset a) n v)) := by
  have align : (physical a).toNat % n = 0 := by
    simp only [Early.legal,Bool.and_eq_true,beq_iff_eq] at legal
    exact legal.1.2
  have eq : deepPA.toNat + deepSize = initStackPA.toNat := by decide +kernel
  change (Span.mk deepPA (deepSize + initStackSize) (fun _ => 0)).covers (physical a) n = true at hit
  simp only [Span.covers,Bool.and_eq_true,decide_eq_true_eq] at hit
  by_cases h : initStackPA.toNat ≤ (physical a).toNat
  · let j := (physical a).toNat - initStackPA.toNat
    have off : offset a = deepSize+j := by
      change (physical a).toNat - deepPA.toNat = _
      unfold j
      omega
    have high : (Span.mk initStackPA initStackSize (upper st)).covers (physical a) n = true := by
      simp only [Span.covers,Bool.and_eq_true,decide_eq_true_eq]
      omega
    obtain ⟨hu,hl⟩ := put_upper lo st j n v
    rw [spans,access,ite_eq_left high,Span.read,read_upper,off,spans,hu,hl]
    cases v <;> rfl
  have endLow : (physical a).toNat + n ≤ initStackPA.toNat := by
    have al : initStackPA.toNat % 8 = 0 := by decide +kernel
    rcases width with rfl | rfl | rfl | rfl <;> omega
  have miss : ¬ (Span.mk initStackPA initStackSize (upper st)).covers (physical a) n = true := by
    simp [Span.covers,h]
  have low : (Span.mk deepPA deepSize (lower lo st)).covers (physical a) n = true := by
    simp only [Span.covers,Bool.and_eq_true,decide_eq_true_eq]
    omega
  have lim : (physical a).toNat - deepPA.toNat + n ≤ deepSize := by omega
  obtain ⟨hl,hu⟩ := put_lower lo st _ _ v lim
  have off : offset a = (physical a).toNat - deepPA.toNat := rfl
  rw [spans,access,ite_eq_right miss,
    access_low _ _ _ (fun s hs => Nat.lt_of_lt_of_le (Nat.lt_of_not_ge h) (after s hs)) _ low,
    off,spans,hu,hl,read_lower _ _ _ _ lim]
  rfl

end Reloc.Split
end M0.Runtime
