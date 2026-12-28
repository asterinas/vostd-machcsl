import M0.Memory.FrameMeta.Extrema.Link
import M0.Runtime.Metadata.Table

/-! Interpret any published EarlyBootInfo array that fits the table.
All cursor bounds follow from its length. Once the seed has been found,
the machine proof needs no schedule or prescribed number of records. -/
namespace M0.FrameMeta.Extrema
open MachCSL M0.Early M0.Mapped M0.Regions.Normalize M0.Runtime
open M0.Runtime.Metadata (PublishedTable capacity)
set_option maxHeartbeats 6500000
set_option maxRecDepth 65536

def cursor (i : Nat) := KA.earlyInfo + 0x48 + BitVec.ofNat 64 (24 * i)

private theorem slot :
    ∀ j : Fin capacity,
      let p := cursor j.val
      let a := Report.info + 0x38 + BitVec.ofNat 64 (24*j.val)
      legal p 1 Allocation.imageBank = true ∧ physical p = a+16 ∧
      legal (p-16) 8 Allocation.imageBank = true ∧ physical (p-16) = a ∧
      legal (p-8) 8 Allocation.imageBank = true ∧ physical (p-8) = a+8 := by
  decide +kernel

private theorem succ (i : Nat) : cursor (i+1) = cursor i + 24 := by
  simp only [cursor,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]
  rfl

variable {i : Nat} {m : Memory} {x : Region} {xs : List Region}

theorem ofEntry (hi : i < capacity) (h : Report.Entry m i x) :
    Row Allocation.imageBank m (cursor i) x := by
  obtain ⟨ht,tag,hs,start,hn,size⟩ := slot ⟨i,hi⟩
  exact ⟨⟨ht,tag.symm ▸ h.2.2⟩,⟨hs,start.symm ▸ h.1⟩,⟨hn,size.symm ▸ h.2.1⟩⟩

theorem ofEntries (fits : i + xs.length ≤ capacity)
    (h : ∀ j : Fin xs.length, Report.Entry m (i+j.val) xs[j]) :
    Rows Allocation.imageBank m (cursor i) xs := by
  induction xs generalizing i with
  | nil => trivial
  | cons x xs ih =>
    simp only [List.length_cons] at fits
    refine ⟨ofEntry (by omega) (h ⟨0,by simp⟩),?_⟩
    rw [← succ]
    apply ih (by omega)
    intro j
    rw [show i+1+j.val = i+(j.val+1) by omega]
    exact h ⟨j.val+1, Nat.succ_lt_succ j.isLt⟩

theorem cursorRange (fits : i + xs.length ≤ capacity) :
    (cursor i).toNat + 24*xs.length < 2^64 := by
  have start : (KA.earlyInfo+0x48).toNat = 0xffffffff8028c588 := by decide +kernel
  change i + xs.length ≤ 512 at fits
  rw [cursor,BitVec.toNat_add,start,BitVec.toNat_ofNat]
  omega

/-- The table may have a variable prefix, including untracked records
and the record used to seed the two accumulators. -/
theorem suffix {head : List Region} (fits : (head ++ xs).length ≤ capacity)
    (table : PublishedTable m (head ++ xs)) :
    Rows Allocation.imageBank m (cursor head.length) xs := by
  rw [List.length_append] at fits
  apply ofEntries fits
  intro j
  have hj : head.length + j.val < (head ++ xs).length := by
    rw [List.length_append]; exact Nat.add_lt_add_left j.isLt _
  have entry := table.2 ⟨_,hj⟩
  change Report.Entry m (head.length + j.val) ((head ++ xs)[head.length + j.val]'hj) at entry
  simp only [List.getElem_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left] at entry
  exact entry

theorem published {head : List Region} (fits : (head ++ xs).length ≤ capacity)
    (table : PublishedTable m (head ++ xs)) (a : Pass) {lo hi : Nat} {r : RegMap}
    (bounds : Bounds lo hi xs) (ne : xs ≠ [])
    (live : Live a r (cursor head.length) (limit (cursor head.length) xs) lo hi) :
    ∃ q path, path ⊆ a.code.sites ∧ Saved r q ∧
      Live a q (limit (cursor head.length) xs) (limit (cursor head.length) xs) lo (a.result hi xs) ∧
      Early.run a.entry ⟨r,m⟩ path Allocation.imageBank = some (a.finish,⟨q,m⟩) :=
  run (linked a) bounds ne (cursorRange (by rwa [List.length_append] at fits)) (suffix fits table) live

end M0.FrameMeta.Extrema
