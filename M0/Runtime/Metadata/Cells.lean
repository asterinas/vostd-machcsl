import M0.Runtime.Metadata.Route

/-! A small footprint for the frame metadata scan. The boot stack is
split at the very same boundary used by the saved FDT caller registers.
For the table only the two words and first tag byte per record matter. -/
namespace M0.Runtime.Metadata
open MachCSL LeanRV64D M0.Early M0.Regions.Normalize M0.Rust.PostFdt Report

set_option maxRecDepth 32768
set_option maxHeartbeats 2400000

def slot (a : PAddr) (n : Nat) (v : BitVec (8*n)) : Span := ⟨a,n,nthByte v⟩
def lower := KA.stackTop - 0x280
def flag := Logger.logPA + 24

def table (vs : Bytes) : Span := ⟨Report.info,0x3040,vs⟩

def fixed (vs : Bytes) : Memory :=
  table vs :: slot earlyPA 4 2 :: slot Logger.logPA 1 8 :: slot flag 1 0 :: [slot Rust.serialPA 4 2]

def work (xs ys vs : Bytes) : Memory :=
  ⟨lower,0x1a8,xs⟩ :: ⟨savePA,0x28,ys⟩ :: fixed vs

def footprint := (work (fun _ => 0) (fun _ => 0) (fun _ => 0)).map View.area

theorem sameArea (xs ys vs : Bytes) : (work xs ys vs).map View.area = footprint := rfl

theorem disjoint (xs ys vs : Bytes) : View.separated (work xs ys vs) := by
  unfold View.separated
  rw [sameArea]
  decide +kernel

def inside (p : View.Interval) :=
  Geometry.imageStart ≤ p.start ∧ p.start + p.len ≤ Geometry.imageEnd

theorem insideImage : ∀ p ∈ footprint, inside p := by
  have h : footprint.all (fun p =>
      decide (Geometry.imageStart ≤ p.start ∧ p.start + p.len ≤ Geometry.imageEnd)) = true := by
    decide +kernel
  intro p hp
  unfold inside
  exact of_decide_eq_true (List.all_eq_true.mp h p hp)

theorem backing {b : BootConfig} (v : (layoutFor b).Valid) (xs ys vs : Bytes) :
    View.backed b.ram (work xs ys vs) := by
  intro p hp
  rw [sameArea] at hp
  obtain ⟨lo,hi⟩ := insideImage p hp
  exact ⟨Nat.le_trans (Nat.le_of_lt v.before) lo, Nat.le_trans hi
    (Nat.le_of_lt (Nat.lt_trans v.gap (Nat.lt_trans v.blob v.after)))⟩

theorem extract {m : Memory} {a : PAddr} {n : Nat} {x : BitVec (8*n)} (h : Word m a n x) :
    ∃ s ∈ m, View.Subspan (slot a n x) s := by
  induction m with
  | nil => contradiction
  | cons s m ih =>
    by_cases hc : s.covers a n = true
    · have he := (Allocation.head_word hc).mp h
      refine ⟨s,List.mem_cons_self, View.inside_iff.mpr hc, ?_⟩
      intro j hj
      change nthByte x j = s.bytes (s.offset a + j)
      rw [← he]
      exact nth_read s.bytes (s.offset a) n j hj
    obtain ⟨u,hu,sub⟩ := ih ((Allocation.cons_word hc).mp h)
    exact ⟨u,List.mem_cons_of_mem _ hu,sub⟩

end M0.Runtime.Metadata
