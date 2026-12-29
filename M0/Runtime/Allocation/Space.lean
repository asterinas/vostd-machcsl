import M0.Runtime.Allocation.Call

/-! Reduce the per-loop memory premises to physical intervals. In the
runtime layout the stack frame crosses a saved-register boundary and
the source page spans writable data, BSS and the published device tree.
Every actual doubleword is wholly inside one interval. -/

namespace M0.Runtime.Allocation
open MachCSL LeanRV64D M0.Early M0.Runtime.View M0.Rust.PostFdt

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

structure Space (b : BootConfig) (m : Memory) : Prop where
  sep : View.separated m
  low : View.available m ⟨(KA.stackTop - 0x280).toNat,0x1a8⟩
  high : View.available m ⟨savePA.toNat,0x28⟩
  data : View.available m ⟨Input.Tail.dataPA.toNat,Input.Tail.dataSize⟩
  gaps : ∀ i, View.available m (area (Input.Tail.bssGap i))
  globals : View.available m ⟨globalPA.toNat,56⟩
  once : View.available m ⟨oncePA.toNat,8⟩
  arena : View.available m ⟨Input.Tail.apPA.toNat,Input.Tail.apSize b⟩
  listId : View.available m ⟨Input.Tail.idPA.toNat,8⟩
  count : View.available m ⟨Input.Tail.countPA.toNat,4⟩
  logger : View.available m ⟨Input.Tail.loggerPA.toNat,16⟩

variable {b : BootConfig} {m t : Memory} {a : PAddr} {n i : Nat}

theorem Space.transport (h : Space b m) (shape : t.map area = m.map area) : Space b t := by
  obtain ⟨sep,l,r,d,z,g,o,p,id,count,logger⟩ := h
  constructor <;> simp only [View.available,View.separated,shape] <;> assumption

theorem hasWord (h : View.available m ⟨a.toNat,n⟩) : Has m a n := by
  induction m with
  | nil => simp [View.available] at h
  | cons s m ih =>
    by_cases hit : s.covers a n = true
    · exact ⟨_,(head_word hit).mpr rfl⟩
    obtain ⟨v,hv⟩ := ih ((View.available_cons.mp h).resolve_left fun hi => hit (inside_iff.mp hi))
    exact ⟨v,(cons_word hit).mpr hv⟩

theorem hasInside {d : Interval} (h : View.available m d)
    (inside : (Interval.mk a.toNat n).inside d) : Has m a n := by
  obtain ⟨p,hp,hd⟩ := h
  exact hasWord ⟨p,hp,Interval.trans inside hd⟩

/-- A field must fit in one of the actual BSS gaps, irrespective of
which side of the two Once cells the linker chose. -/
def inGap (p : Interval) := ∃ i, p.inside (area (Input.Tail.bssGap i))

instance (p : Interval) : Decidable (inGap p) := by
  unfold inGap Interval.inside
  infer_instance

theorem Space.bssRange (h : Space b m) {p : Interval}
    (hit : inGap p := by decide +kernel) : View.available m p := by
  obtain ⟨i,inc⟩ := hit
  obtain ⟨q,hq,sub⟩ := h.gaps i
  exact ⟨q,hq,Interval.trans inc sub⟩

theorem Space.bssWord (h : Space b m)
    (hit : inGap ⟨a.toNat,n⟩ := by decide +kernel) : Has m a n :=
  hasWord (h.bssRange hit)

theorem wholeWord (sep : View.separated m) (h : Has m a n) (pos : 0 < n := by decide) :
    Whole a n m := by
  obtain ⟨v,hv⟩ := h
  obtain ⟨q,hq,inc⟩ := View.required hv
  intro s hs hit
  have eq : area s = q := by
    by_cases ne : area s = q
    · exact ne
    have rel := List.Pairwise.forall_of_forall_of_flip (l := m.map area)
      (R := fun x y => x.apart y ∨ x = y) (fun x _ => Or.inr rfl)
      (List.Pairwise.imp (fun h => Or.inl h) sep)
      (List.Pairwise.imp (fun h => Or.inl (Or.symm h)) sep)
    have pair := (rel (List.mem_map_of_mem hs) hq).resolve_right ne
    have first := View.inside_iff.mpr hit
    simp only [Interval.apart,Interval.inside] at pair first inc
    omega
  exact View.inside_iff.mp (eq.symm ▸ inc)

theorem Space.stack (h : Space b m) : Stack m := by
  intro i hi
  have loc := wordAt_eq (a := framePA) (i := i) (by
    have : framePA.toNat < 2^32 := by decide +kernel
    omega)
  have fixed : framePA.toNat + 40 = savePA.toNat ∧
      (KA.stackTop-0x280).toNat + 0x1a8 = savePA.toNat := by decide +kernel
  by_cases first : i < 5
  · apply hasInside h.low
    simp only [Interval.inside]
    omega
  apply hasInside h.high
  simp only [Interval.inside]
  omega

/-- Check each doubleword of the linked CPU-local source page. It may
lie in the data image, a published record or any residual BSS gap.
The containment check rejects a read straddling a span boundary. -/
private theorem sourceCoverage : ∀ i : Fin 512,
    let p := Interval.mk (sourcePA.toNat + 8 * i.val) 8
    p.inside ⟨Input.Tail.dataPA.toNat,Input.Tail.dataSize⟩ ∨
    p.inside ⟨globalPA.toNat,56⟩ ∨ p.inside ⟨oncePA.toNat,8⟩ ∨ inGap p := by
  unfold Interval.inside
  decide +kernel

theorem Space.source (h : Space b m) : Readable m sourcePA := by
  intro i hi
  have hit := sourceCoverage ⟨i,hi⟩
  simp only [← src_eq (Nat.le_of_lt hi)] at hit
  rcases hit with data | record | once | gap
  · exact hasInside h.data data
  · exact hasInside h.globals record
  · exact hasInside h.once once
  · exact h.bssWord gap

theorem Space.cells (h : Space b m) {allowHigh : Bool} (p : Plan b allowHigh) : TableSpace b m := by
  intro i hi
  have bot := p.cell_eq (Nat.le_of_lt hi)
  have top := Nat.le_trans (p.cellTop hi) p.startLimit
  rw [p.table_eq] at bot
  apply hasInside h.arena
  exact ⟨by simp only [bot]; omega,by simp only [Input.Tail.apEnd]; exact top⟩

theorem Space.backing (h : Space b m) {allowHigh : Bool} (p : Plan b allowHigh) (bound : metaStart b ≤ linearLimit) :
    Backing b m := by
  have dest (i : Nat) (hi : i < b.harts-1) : Readable m (dst b i) := by
    intro j hj
    have page := p.page bound hi
    have upper : (dst b i).toNat + 4096 ≤ metaStart b := by
      rw [p.dst_eq (Nat.le_of_lt hi), ← step]
      exact pages hi
    have low := page.low
    rw [p.table_eq] at low
    have addr := page.dstWord (Nat.le_of_lt hj)
    apply hasInside h.arena
    simp only [Interval.inside, Input.Tail.apEnd]
    omega
  exact ⟨h.source, fun i hi => h.cells p i (Nat.lt_of_lt_of_le hi p.words.2),
    dest, h.sep⟩

end M0.Runtime.Allocation
