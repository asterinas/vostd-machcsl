import M0.Runtime.FrameAllocator.Advance.Bounds

/-! Distinct submissions from the normalized table cannot abut. A
change of source row crosses the kernel or DTB. A change of piece
within a row crosses a nonempty early allocator reservation. -/
namespace M0.Runtime.FrameAllocator.Advance
open MachCSL Metadata Metadata.Borrow Allocation Pools M0.Regions.Normalize
open Scan (Interval Side)
open Schedule (Job)

set_option maxHeartbeats 1500000
set_option maxRecDepth 65536

variable {b : BootConfig} {c : Cursors} {r : FreeRAM} {x y : Job}
    {u v : PAddr} {i j : Side} {a d : Interval}

private theorem sameSide (touch : u.toNat + 1 = v.toNat)
    (first : ((cut a d).get i).contains u) (second : ((cut a d).get j).contains v) : i = j := by
  have splitPos (hit : (cut a d).right.contains v) : d.nonempty = true := by
    by_cases pos : d.nonempty = true
    · exact pos
    rw [cut,ite_eq_right pos] at hit
    exact Interval.nonempty_of_contains hit
  cases i <;> cases j
  · rfl
  · have active := splitPos second
    have gap := Interval.positive active
    simp only [Pair.get,cut,active,ite_true,Interval.before,Interval.after,
      Interval.contains,BitVec.ult_eq_decide,decide_eq_true_eq] at first second
    split at first <;> split at second <;>
      simp only [BitVec.lt_def,BitVec.le_def] at * <;> omega
  · have backwards := separated a d v u second first
    rw [BitVec.lt_def] at backwards
    omega
  rfl

private theorem row {z : Job} (mem : z ∈ schedule b c) :
    z.region ∈ (layoutFor b).regions ∧ z.region.tag = 8 := by
  obtain ⟨ys,zs,eq⟩ := List.mem_iff_append.mp mem
  have suffix : (z::zs) <:+ schedule b c := ⟨ys,eq.symm⟩
  obtain ⟨_,lt,found,tag,_⟩ := Schedule.locate suffix
  exact ⟨found ▸ List.getElem_mem lt,tag⟩

private theorem sameRow (p : Plan b) (first : x ∈ schedule b c) (second : y ∈ schedule b c)
    (touch : u.toNat + 1 = v.toNat)
    (left : (source x.region).contains u) (right : (source y.region).contains v) :
    x.region = y.region := by
  let l := layoutFor b
  obtain ⟨_,before,kernel,gap,blob,after,top,_⟩ := (show l.Valid from p.layout)
  have bounds {i j : Nat} {a : PAddr} (lt : i < j) (small : j < 2^64)
      (hit : (source (span i j 8)).contains a) : i ≤ a.toNat ∧ a.toNat < j := by
    obtain ⟨start,_,stop⟩ := span_eq lt small 8
    rw [Interval.contains,BitVec.lt_def,BitVec.le_def,Schedule.source_stop (by omega),stop] at hit
    exact ⟨start ▸ hit.1,hit.2⟩
  have locate {z : Job} {a : PAddr} (mem : z ∈ schedule b c)
      (hit : (source z.region).contains a) :
      (z.region = span l.ram.base l.kernelStart 8 ∧ a.toNat < l.kernelStart) ∨
      (z.region = l.main ∧ l.kernelEnd ≤ a.toNat ∧ a.toNat < l.dtbStart) ∨
      (z.region = span l.dtbEnd l.ram.limit 8 ∧ l.dtbEnd ≤ a.toNat) := by
    obtain ⟨found,usable⟩ := row mem
    simp only [RegionLayout.regions,List.mem_cons,List.not_mem_nil,or_false] at found
    rcases found with eq | eq | eq | eq | eq | eq <;> rw [eq] at usable hit
    · simp [span] at usable
    · exact .inl ⟨eq,(bounds before (by omega) hit).2⟩
    · simp [span] at usable
    · exact .inr (.inl ⟨eq,bounds gap (by omega) hit⟩)
    · simp [span] at usable
    exact .inr (.inr ⟨eq,(bounds after top hit).1⟩)
  rcases locate first left with ⟨i,_⟩ | ⟨i,_,_⟩ | ⟨i,_⟩ <;>
    rcases locate second right with ⟨j,_⟩ | ⟨j,_,_⟩ | ⟨j,_⟩ <;>
      first | exact i.trans j.symm | omega

private theorem coincident (p : Plan b) (first : x ∈ schedule b c) (second : y ∈ schedule b c)
    (touch : u.toNat + 1 = v.toNat)
    (left : (value b c x).contains u) (right : (value b c y).contains v) :
    value b c x = value b c y := by
  simp only [value,Schedule.Job.value,Schedule.pair,Iterator.piece,Iterator.nested] at left right ⊢
  have f := (Pair.covered left).1
  have s := (Pair.covered right).1
  have roweq := sameRow p first second touch (Pair.covered f).1 (Pair.covered s).1
  rw [roweq] at f left ⊢
  have outer := sameSide touch f s
  rw [outer] at left ⊢
  rw [sameSide touch left right]

theorem gap (p : Plan b) (supply : Captured.Supply b c r) {xs : List Job}
    (suf : (x::xs) <:+ schedule b c) (later : y ∈ xs) :
    (value b c x).hi < (value b c y).lo := by
  have first := suf.mem List.mem_cons_self
  have second := suf.mem (List.mem_cons_of_mem _ later)
  let u := BitVec.ofNat 64 ((value b c x).hi.toNat-1)
  let v := (value b c y).lo
  have pos := (bounded p supply first).nonempty
  rw [BitVec.lt_def] at pos
  have last : u.toNat + 1 = (value b c x).hi.toNat := by
    rw [show u.toNat = _ from BitVec.toNat_ofNat ..,Nat.mod_eq_of_lt (by omega)]
    omega
  have left : (value b c x).contains u := by
    rw [Interval.contains,BitVec.le_def,BitVec.lt_def]; omega
  have right : (value b c y).contains v :=
    ⟨Nat.le_refl _,(bounded p supply second).nonempty⟩
  have lt := distinct p suf later left right
  rw [BitVec.lt_def] at lt ⊢
  change _ < v.toNat
  by_cases touch : u.toNat + 1 = v.toNat
  · have same := coincident p first second touch left right
    rw [same] at left
    exact False.elim (Nat.not_lt_of_ge left.1 lt)
  omega

end M0.Runtime.FrameAllocator.Advance
