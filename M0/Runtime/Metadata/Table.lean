import M0.Runtime.Metadata.Cells
import Batteries.Tactic.OpenPrivate

/-! Reading a field from the larger machine memory is equivalent to
reading at its offset in the contiguous EarlyBootInfo subrange. -/
namespace M0.Runtime
open MachCSL LeanRV64D M0.Early M0.Regions.Normalize Report
open private M0.Runtime.Report.unchanged from M0.Runtime.TailResult

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

namespace View

def hasSpan (m : Memory) (s : Span) := ∃ d ∈ m, Subspan s d

theorem take {m : Memory} {base : PAddr} {n : Nat}
    (h : available m ⟨base.toNat,n⟩) : ∃ xs : Bytes, hasSpan m ⟨base,n,xs⟩ := by
  obtain ⟨p,hp,sub⟩ := h
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hp
  exact ⟨fun j => s.bytes (base.toNat - s.base.toNat + j),s,hs,sub,fun _ _ => rfl⟩

theorem field {m : Memory} {s : Span} {a : PAddr} {n : Nat} {x : BitVec (8*n)}
    (hm : View.separated m) (has : hasSpan m s) (hit : s.covers a n = true) :
    Word m a n x ↔ s.read a n = x := by
  obtain ⟨f,hf⟩ := exists_bytes hm
  obtain ⟨d,hd,sub⟩ := has
  have ha : available m ⟨a.toNat,n⟩ :=
    ⟨_,List.mem_map_of_mem hd,Interval.trans (inside_iff.mpr hit) sub.1⟩
  obtain ⟨m',out,_⟩ := realize hm hf ha none
  rw [M0.Runtime.Report.unchanged out] at out
  unfold Word
  rw [out,load (Subspan.fits sub (hf d hd)) hit]
  simp

end View

namespace Metadata
variable {b : BootConfig} {m : Memory} {vs : Bytes}

theorem fieldAt {a : PAddr} {n : Nat} {x : BitVec (8*n)} (hm : View.separated m)
    (has : View.hasSpan m (table vs)) (off : Nat)
    (ha : a.toNat = Report.info.toNat + off) (ho : off + n ≤ 0x3040) :
    Word m a n x ↔ read vs off n = x := by
  have hc : (table vs).covers a n = true := by
    apply View.inside_iff.mp
    simp only [table, View.Interval.inside, View.area]
    omega
  rw [View.field hm has hc]
  simp only [Span.read,Span.offset,table,ha,Nat.add_sub_cancel_left]

private theorem one (xs : Bytes) (off : Nat) : read xs off 1 = xs off := by
  have h := nth_read xs off 1 0 (by decide)
  rw [Nat.add_zero,nthByte_one] at h
  exact h

/-- EarlyBootInfo reserves 0x3000 bytes before the length field. Each
record has two doublewords, a tag and seven unconstrained padding bytes. -/
def capacity : Nat := 0x3000 / 24

def PublishedTable (m : Memory) (rs : List Region) : Prop :=
  Word m (Report.info + 0x3038) 8 (BitVec.ofNat 64 rs.length) ∧
    ∀ i : Fin rs.length, Entry m i rs[i]

theorem entry_iff (hm : View.separated m) (has : View.hasSpan m (table vs))
    (i : Nat) (hi : i < capacity) (r : Region) :
    Entry m i r ↔ r.atOffset (Early.slice vs 0x38) (i*24) := by
  change i < 512 at hi
  have hi' : Report.info.toNat = 0x8028c540 := by decide +kernel
  let a := Report.info + 0x38 + BitVec.ofNat 64 (24 * i)
  have h0 : a.toNat = Report.info.toNat + (0x38 + i*24) := by
    simp only [a,BitVec.toNat_add,BitVec.toNat_ofNat,hi',show (0x38 : PAddr).toNat = 56 by rfl]
    omega
  have h1 : (a+8).toNat = Report.info.toNat + (0x38 + (i*24+8)) := by
    rw [BitVec.toNat_add,h0]
    change (_ + 8) % 2^64 = _
    omega
  have h2 : (a+16).toNat = Report.info.toNat + (0x38 + (i*24+16)) := by
    rw [BitVec.toNat_add,h0]
    change (_ + 16) % 2^64 = _
    omega
  unfold Entry Region.atOffset
  dsimp only
  rw [Allocator.read_slice, Allocator.read_slice, fieldAt hm has _ h0 (by omega),
      fieldAt hm has _ h1 (by omega), fieldAt hm has _ h2 (by omega), one]
  rfl

theorem publishedTable_iff (hm : View.separated m) (has : View.hasSpan m (table vs))
    {rs : List Region} (fits : rs.length ≤ capacity) :
    PublishedTable m rs ↔ encodes (Early.slice vs 0x38) rs := by
  unfold PublishedTable encodes
  have ha : (Report.info + 0x3038).toNat = Report.info.toNat + (0x38+0x3000) := by decide +kernel
  rw [fieldAt hm has _ ha (by decide), Allocator.read_slice]
  apply and_congr_right
  intro _
  constructor
  · intro h i hi
    exact (entry_iff hm has i (Nat.lt_of_lt_of_le hi fits) _).mp (h ⟨i,hi⟩)
  intro h i
  exact (entry_iff hm has i (Nat.lt_of_lt_of_le i.isLt fits) _).mpr (h _ _)

theorem regions_iff (hm : View.separated m) (has : View.hasSpan m (table vs)) :
    Report.Regions b m ↔ encodes (Early.slice vs 0x38) (layoutFor b).regions :=
  publishedTable_iff hm has (show (layoutFor b).regions.length ≤ capacity from
    show 6 ≤ 512 by decide)

end Metadata
end M0.Runtime
