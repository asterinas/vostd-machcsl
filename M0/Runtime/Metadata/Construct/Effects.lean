import M0.Runtime.Metadata.Construct.Spec
import M0.Runtime.Metadata.ReturnSegment.Link

/-! Compose claims for consecutive disjoint frame ranges. The only
non-descriptor write in the body is a single spill at the base of the
constructor frame. Saved registers and tracking endpoints survive. -/
namespace M0.Runtime.Metadata.Construct
open MachCSL M0.Early Allocation Borrow
open FrameMeta (metaSP)
open Scan (Interval)
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 1500000

variable {q : SegmentKind} {b : BootConfig} {x : Interval} {i j k : Nat} {m n t : Memory}
    {a : PAddr} {s u : State}

private theorem offFrame (p : Plan b) (h : Slot.Frame b a) (d : Nat) (hd : d < 8) :
    apart (physical Unused.sp) 8 (Slot.pa b a d) 8 :=
  .inl (Nat.le_trans (by decide +kernel) (h.afterDataAt p d hd))

namespace Effects

theorem single {kind : Claim.Kind} (claim : Fill.PostAt q kind b s u (frame x i)) :
    Effects q b x i (i+1) s.mem u.mem := by
  refine ⟨claim.writes.toShape,fun old _ rest => claim.writes.keep old (rest i (by omega) (by omega)),?_⟩
  intro d lo hi
  have : d = i := by omega
  subst d
  exact claim.owned

theorem spill (edit : Writes m n (physical Unused.sp) 8) : Effects q b x i i m n :=
  ⟨edit.toShape,fun old sep _ => edit.keep old sep,fun _ _ _ => by omega⟩

theorem data (p : Plan b) (h : SpanOK b x) (last : j ≤ length x)
    (effect : Effects q b x i j m n) {d : Nat} {w : BitVec (8*d)}
    (old : Word m a d w)
    (clear : apart (physical Unused.sp) 8 a d := by decide +kernel)
    (small : a.toNat + d ≤ Input.Tail.apPA.toNat := by decide +kernel) : Word n a d w :=
  effect.keep old clear fun _ _ bound =>
    .inr (Nat.le_trans small ((h.page (Nat.lt_of_lt_of_le bound last)).afterData p))

theorem saved {r : RegMap} (p : Plan b) (h : SpanOK b x) (last : j ≤ length x)
    (effect : Effects q b x i j m n) (old : Unused.Saved r m) : Unused.Saved r n := by
  have safe : Unused.callee.all (fun item => let pa := physical (Unused.sp + item.2.signExtend 64)
      decide (apart (physical Unused.sp) 8 pa 8 ∧ pa.toNat + 8 ≤ Input.Tail.apPA.toNat)) =
      true := by decide +kernel
  intro item hi
  have cell := old item hi
  obtain ⟨sep,below⟩ := of_decide_eq_true (List.all_eq_true.mp safe item hi)
  exact ⟨cell.1,effect.data p h last cell.2 sep below⟩

theorem published (p : Plan b) (h : SpanOK b x) (last : j ≤ length x)
    (effect : Effects q b x i j m n) (old : Track.Published (Track.region b) m) :
    Track.Published (Track.region b) n :=
  ⟨effect.data p h last old.beginAt,effect.data p h last old.endAt⟩

private theorem side (p : Plan b) (h : SpanOK b x) (last : j ≤ length x)
    (effect : Effects q b x i j m n) (f : Slot.Frame b a)
    (other : ∀ d, i ≤ d → d < j → frame x d ≠ a)
    (old : Slot.Side b m a) : Slot.Side b n a := by
  intro field bound count table
  apply effect.keep (old field bound count table) (offFrame p f field bound)
  intro d lo hi
  exact (h.page (Nat.lt_of_lt_of_le hi last)).apart f p (other d lo hi) field bound

theorem retain {value : PAddr} (p : Plan b) (h : SpanOK b x) (last : j ≤ length x)
    (effect : Effects q b x i j m n) (f : Slot.Frame b a)
    (other : ∀ d, i ≤ d → d < j → frame x d ≠ a)
    (old : Fill.OwnedAt b m a value) : Fill.OwnedAt b n a value := by
  refine ⟨effect.keep old.table (offFrame p f 6 (by decide)) ?_,
    effect.keep old.count (offFrame p f 5 (by decide)) ?_,effect.side p h last f other old.side⟩
  all_goals
    intro d lo hi
    exact (h.page (Nat.lt_of_lt_of_le hi last)).apart f p (other d lo hi) _ (by decide)

theorem cell (p : Plan b) (h : SpanOK b x) (last : j ≤ length x)
    (effect : Effects q b x i j m n) (f : Slot.Frame b a)
    (other : ∀ d, i ≤ d → d < j → frame x d ≠ a)
    (old : Slot.Cell b m a) : Slot.Cell b n a := by
  refine ⟨effect.keep old.unused (offFrame p f 5 (by decide)) ?_,effect.has old.vtable,
    effect.side p h last f other old.side⟩
  intro d lo hi
  exact (h.page (Nat.lt_of_lt_of_le hi last)).apart f p (other d lo hi) 5 (by decide)

theorem trans (p : Plan b) (h : SpanOK b x) (ij : i ≤ j) (jk : j ≤ k)
    (last : k ≤ length x) (first : Effects q b x i j m n) (rest : Effects q b x j k n t) :
    Effects q b x i k m t := by
  refine ⟨first.toShape.trans rest.toShape,?_,?_⟩
  · intro a len value old stack safe
    exact rest.keep (first.keep old stack (fun d lo hi => safe d lo (by omega))) stack
      (fun d lo hi => safe d (by omega) hi)
  intro d lo hi
  by_cases early : d < j
  · exact rest.retain p h last (h.page (by omega))
      (fun q l u => Ne.symm (h.distinct (by omega) (by omega))) (first.filled d lo early)
  exact rest.filled d (by omega) hi

end Effects
end M0.Runtime.Metadata.Construct
