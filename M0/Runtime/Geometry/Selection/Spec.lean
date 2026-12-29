import M0.Runtime.Geometry.SelectionPath
import M0.Memory.FrameMeta.Extrema.Seed

/-! Register-level contract for the low and high pool scan. The two
candidates are compared independently. Empty or equal-sized candidates
leave the earlier winner in place. Only tag 8 is usable. -/
namespace M0.Runtime.Geometry.Selection
open MachCSL LeanRV64D M0.Bare M0.Mapped M0.Early M0.Regions.Normalize
open M0.Runtime.Geometry.Conditions M0.Allocator.Sites
open M0.FrameMeta.Extrema (Row Rows limit cursor)

set_option maxHeartbeats 6000000
set_option maxRecDepth 65536

structure Winners where
  a : Addr
  z : Addr
  u : Addr
  w : Addr
  deriving DecidableEq, Repr

def vacant : Winners := ⟨0,0,0,0⟩

def Winners.Valid (s : Winners) := s.a.toNat ≤ s.z.toNat ∧ s.u.toNat ≤ s.w.toNat
def Winners.low (s : Winners) := s.z.toNat - s.a.toNat
def Winners.high (s : Winners) := s.w.toNat - s.u.toNat

def highBytes (x : Region) := x.stop - max x.start.toNat (2^32)

def classify (x : Region) : Side :=
  if x.stop < 2^32 then .below
  else if x.start.toNat < 2^32 then .crossing
  else if x.start.toNat = 2^32 then .atCut else .above

def Winners.keep (s : Winners) (x : Region) := decide (lowBytes x ≤ s.low)
def Winners.take (s : Winners) (x : Region) := decide (s.high < highBytes x)

def Winners.replace (s : Winners) (x : Region) (keep take : Bool) : Winners :=
  ⟨if keep then s.a else x.start,
   if keep then s.z else BitVec.ofNat 64 (min x.stop (2^32)),
   if take then BitVec.ofNat 64 (max x.start.toNat (2^32)) else s.u,
   if take then BitVec.ofNat 64 x.stop else s.w⟩

def Winners.step (s : Winners) (x : Region) : Winners :=
  if x.tag = 8 then s.replace x (s.keep x) (s.take x) else s

def Winners.select (s : Winners) (xs : List Region) : Winners := xs.foldl Winners.step s

def SoundRow (x : Region) := x.start.toNat < x.stop ∧ x.stop < 2^64

def loopPC := rv_pc% KA.allocatorInit [63]
def nextPC := rv_pc% KA.allocatorInit [61]
def splitPC := rv_pc% KA.allocatorInit [102]

def Live (r : RegMap) (p endPtr : Addr) (s : Winners) : Prop :=
  r.get 5 = 8 ∧ r.get 6 = 0x100000000 ∧ r.get 11 = p ∧ r.get 17 = endPtr ∧
  r.get 9 = s.u ∧ r.get 10 = s.w ∧ r.get 12 = s.u ∧ r.get 13 = s.z ∧
  r.get 14 = s.a ∧ r.get 15 = s.z ∧ r.get 16 = s.a ∧ r.get 18 = s.w

def visitBody (x : Region) (s : Winners) : List Site :=
  if x.tag = 8 then (visit (classify x) (!(s.keep x)) (s.take x)).flatten else []

def trace (s : Winners) : List Region → List Site
  | [] => []
  | x :: xs => allocatorInit_at63 ++ (visitBody x s ++ (allocatorInit_at61 ++ trace (s.step x) xs))

theorem Winners.step_result {s : Winners} {x : Region} (v : s.Valid) (h : SoundRow x) :
    (s.step x).Valid ∧
    (s.step x).low = (if x.tag = 8 then max s.low (lowBytes x) else s.low) ∧
    (s.step x).high = (if x.tag = 8 then max s.high (highBytes x) else s.high) := by
  unfold SoundRow at h
  by_cases ht : x.tag = 8
  · simp only [step,ht,ite_true,replace]
    repeat' split
    all_goals
      simp only [keep,take,decide_eq_true_eq] at *
      simp only [Valid,low,high,lowBytes,highBytes,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt h.2,
        Nat.mod_eq_of_lt (show min x.stop (2^32) < 2^64 by omega),
        Nat.mod_eq_of_lt (show max x.start.toNat (2^32) < 2^64 by omega)] at *
      omega
  · simp only [step,ite_eq_right ht,v,and_self]

theorem Winners.maxima {s : Winners} {xs : List Region} (v : s.Valid)
    (ok : ∀ x ∈ xs, SoundRow x) (l h : Nat) :
    (s.select xs).low ≤ l ∧ (s.select xs).high ≤ h ↔
      (s.low ≤ l ∧ s.high ≤ h) ∧ ∀ x ∈ xs, x.tag = 8 → lowBytes x ≤ l ∧ highBytes x ≤ h := by
  induction xs generalizing s with
  | nil => simp [select]
  | cons x xs ih =>
    obtain ⟨valid,lo,hi⟩ := step_result v (ok x List.mem_cons_self)
    change ((s.step x).select xs).low ≤ l ∧ ((s.step x).select xs).high ≤ h ↔ _
    rw [ih valid (fun y hy => ok y (List.mem_cons_of_mem _ hy)),lo,hi]
    simp only [List.forall_mem_cons]
    by_cases t : x.tag = 8
    · simp only [t,ite_true,true_implies,Nat.max_le]
      exact ⟨fun ⟨⟨⟨a,b⟩,c,d⟩,e⟩ => ⟨⟨a,c⟩,⟨b,d⟩,e⟩,
             fun ⟨⟨a,c⟩,⟨b,d⟩,e⟩ => ⟨⟨⟨a,b⟩,c,d⟩,e⟩⟩
    · simp only [ite_eq_right t]
      exact ⟨fun ⟨a,b⟩ => ⟨a,fun e => False.elim (t e),b⟩,fun ⟨a,_,b⟩ => ⟨a,b⟩⟩

end M0.Runtime.Geometry.Selection
