import M0.Runtime.Kspace.Table.DirectMap.Drop.Spec

/-! The destructor visits lower tags from high to low, then takes the
outer guard. Clearing an already empty tag leaves memory unchanged. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Drop
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Cursor.New
open PadIntegral (Read)

set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {s t u : State} {a limit ra : PAddr} {d i : Nat} {m n : Memory}

open Pool.Transfer

theorem putBack {q k} {x : BitVec (8*k)} (h : Report.Word m q k x) :
    put q k x m = m := by
  induction m with
  | nil => rfl
  | cons f m ih =>
    rw [put]
    split
    · rename_i hit
      rw [←(head_word hit).mp h,Span.set,Span.read,Early.write_same]
    · rename_i miss
      rw [ih ((cons_word miss).mp h)]

theorem selectedBound (limit : PAddr) : 0 < Pack.selected limit ∧ Pack.selected limit < 4 := by
  unfold Pack.selected
  split <;> decide

theorem spillSlot (room : Cursor.Room d) (depth : 16 ≤ d) :
    Slots.valid (saved d) ∧ (physical (saved d)).toNat = initStackPA.toNat + (d-8) := by
  have := room.aligned
  have := room.upper
  rw [saved,show Stack.addr d + (-8) = Stack.addr (d-8) from Stack.minus (n := 8) (by omega)]
  exact Slots.slot _ (by omega) (by omega)

theorem tagPosition (room : Cursor.Room d) (hi : i < 4) :
    (physical (tag d i)).toNat = initStackPA.toNat + (d + (48 + 16 * i)) := by
  have addr : tag d i = Stack.addr d + BitVec.ofNat 64 (48 + 16 * i) := by
    rw [tag,base,BitVec.ofNat_add,BitVec.add_assoc]
    rfl
  rw [addr]
  exact (room.slot _ (by omega) (by omega)).2

def spilled (s : State) (d : Nat) : State :=
  ⟨s.regs.set 2 (Stack.addr d + (-16)),put (physical (saved d)) 8 (s.regs.get 1) s.mem⟩

theorem spillWrites (s : State) (d : Nat) :
    Writes s.mem (spilled s d).mem (physical (saved d)) 8 :=
  Writes.store s.mem _ 8 (s.regs.get 1)


variable {g : Pack.Guard} {lo hi : PAddr}

open private byte from M0.Runtime.Kspace.Pool.Transfer.Global.Layout

theorem basePosition (room : Cursor.Room d) :
    (physical (base d)).toNat = initStackPA.toNat + (d + 48) :=
  (room.slot 48).2

theorem location (room : Cursor.Room d) (j : Nat) (hj : j < 106) :
    (physical (base d + BitVec.ofNat 64 j)).toNat = (physical (base d)).toNat + j := by
  rw [basePosition room,base,show Stack.addr d + 48 = Stack.addr (d+48) from Stack.plus d 48,
    Stack.plus]
  rw [Nat.add_assoc initStackPA.toNat]
  exact (byte (d+48+j) (by have := room.upper; omega)).2.2

def erase (d : Nat) : Nat → Memory → Memory
  | 0, m => m
  | i+1, m => erase d i (put (physical (tag d i)) 8 0 m)

def taken (m : Memory) (d : Nat) (g : Pack.Guard) :=
  put (physical (tag d g.index)) 8 0 m

def finalMem (s : State) (d : Nat) (g : Pack.Guard) :=
  taken (erase d g.index (spilled s d).mem) d g

theorem tagWrites (m : Memory) (d : Nat) (g : Pack.Guard) :
    Writes m (taken m d g) (physical (tag d g.index)) 8 :=
  Writes.store m _ 8 0

theorem eraseWrites (room : Cursor.Room d) (cnt : i ≤ 4) (m : Memory) :
    Writes m (erase d i m) (physical (base d)) (16 * i) := by
  induction i generalizing m with
  | zero => exact Writes.refl _ _ _
  | succ i ih =>
    have hi := tagPosition room (show i < 4 by omega)
    have lo := basePosition room
    exact ((Writes.store m (physical (tag d i)) 8 0).widen (by omega) (by omega)).trans
      ((ih (by omega) _).widen (by omega) (by omega))

theorem eraseZero (empty : ∀ j < i, Read imageBank m (tag d j) 8 0) : erase d i m = m := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [erase,putBack (empty i (by omega)).2]
    exact ih fun j hj => empty j (by omega)

theorem readAfter {q addr : PAddr} {size : Nat} (writes : Writes m n q size)
    (entry : ∃ v, Read imageBank m addr 8 v) : ∃ v, Read imageBank n addr 8 v := by
  obtain ⟨v,old⟩ := entry
  obtain ⟨w,now⟩ := writes.has ⟨v,old.2⟩
  exact ⟨w,old.1,now⟩

theorem eraseEmpty (room : Cursor.Room d) (cnt : i ≤ 4)
    (slots : ∀ j < i, ∃ v, Read imageBank m (tag d j) 8 v) :
    ∀ j < i, Read imageBank (erase d i m) (tag d j) 8 0 := by
  induction i generalizing m with
  | zero => intro j hj; omega
  | succ i ih =>
    intro j hj
    rw [erase]
    by_cases eq : j = i
    · subst j
      obtain ⟨v,old⟩ := slots i hj
      refine ⟨old.1,(eraseWrites room (by omega : i ≤ 4) _).keep (same ⟨v,old.2⟩ 0) (.inl ?_)⟩
      rw [basePosition room,tagPosition room (by omega)]
      omega
    exact ih (by omega) (fun k hk => readAfter (Writes.store _ _ 8 0) (slots k (by omega))) j
      (by omega)

theorem View.transfer {q : PAddr} {size : Nat} (v : View m d a g lo hi)
    (room : Cursor.Room d) (writes : Writes m n q size)
    (below : q.toNat + size ≤ (physical (tag d g.index)).toNat) :
    View n d a g lo hi := by
  have h := g.bound
  have get (j : Nat) {k : Nat} {w : BitVec (8*k)} (low : 16 * g.index ≤ j)
      (upper : j < 106) (word : Read imageBank m (base d + BitVec.ofNat 64 j) k w) :
      Read imageBank n (base d + BitVec.ofNat 64 j) k w := by
    refine ⟨word.1,writes.keep word.2 (.inl ?_)⟩
    rw [location room _ upper,basePosition room]
    rw [tagPosition room h] at below
    omega
  refine ⟨get (16 * g.index) (Nat.le_refl _) (by omega) v.active,?_,
    fun i hi => readAfter writes (v.lower i hi),
    fun i hl hi => get (16 * i) (by omega) (by omega) (v.upper i hl hi),
    get 88 (by omega) (by decide) v.beginAt,get 96 (by omega) (by decide) v.stop,
    get 105 (by omega) (by decide) v.current⟩
  have sum : tag d g.index + 8 = base d + BitVec.ofNat 64 (16 * g.index+8) := by
    rw [tag,BitVec.ofNat_add,BitVec.add_assoc]; rfl
  rw [sum]
  exact get (16 * g.index + 8) (by omega) (by omega) (sum ▸ v.descriptor)

theorem ReadyAt.afterPush (h : ReadyAt s d a g lo hi) :
    View (spilled s d).mem d a g lo hi := by
  apply h.view.transfer h.room (spillWrites s d)
  rw [(spillSlot h.room h.depth).2,tagPosition h.room g.bound]
  omega

theorem ReadyAt.afterErase (h : ReadyAt s d a g lo hi) :
    View (erase d g.index (spilled s d).mem) d a g lo hi := by
  apply h.afterPush.transfer h.room (eraseWrites h.room (Nat.le_of_lt g.bound) _)
  rw [basePosition h.room,tagPosition h.room g.bound]
  omega

theorem tagEdits (room : Cursor.Room d) (s : State) (g : Pack.Guard) :
    Writes (spilled s d).mem (finalMem s d g) (physical (base d)) 64 := by
  have h := g.bound
  have hi := tagPosition room h
  have lo := basePosition room
  exact ((eraseWrites room (Nat.le_of_lt h) (spilled s d).mem).widen (by omega) (by omega)).trans
    ((tagWrites _ d g).widen (by omega) (by omega))

theorem ReadyAt.exactEdits (h : ReadyAt s d a g lo hi)
    (empty : ∀ i < g.index, Read imageBank s.mem (tag d i) 8 0) :
    Writes (spilled s d).mem (finalMem s d g) (physical (tag d g.index)) 8 := by
  have old (i : Nat) (hi : i < g.index) : Read imageBank (spilled s d).mem (tag d i) 8 0 := by
    refine ⟨(empty i hi).1,(spillWrites s d).keep (empty i hi).2 (.inl ?_)⟩
    rw [(spillSlot h.room h.depth).2,tagPosition h.room (Nat.lt_trans hi g.bound)]
    omega
  rw [finalMem,eraseZero old]
  exact tagWrites _ _ _

theorem ReadyAt.emptyTags (h : ReadyAt s d a g lo hi) :
    ∀ i < 4, Read imageBank (finalMem s d g) (tag d i) 8 0 := by
  intro i bound
  by_cases active : i = g.index
  · subst i
    have old := h.afterErase.active
    exact ⟨old.1,same ⟨_,old.2⟩ 0⟩
  have old : Read imageBank (erase d g.index (spilled s d).mem) (tag d i) 8 0 := by
    rcases (show i < g.index ∨ g.index < i by omega) with lower|upper
    · exact eraseEmpty h.room (Nat.le_of_lt g.bound) h.afterPush.lower i lower
    exact h.afterErase.upper i upper bound
  refine ⟨old.1,(tagWrites _ d g).keep old.2 ?_⟩
  unfold apart
  rw [tagPosition h.room bound,tagPosition h.room g.bound]
  omega

theorem ReadyAt.savedLink (h : ReadyAt s d a g lo hi) :
    Read imageBank (finalMem s d g) (saved d) 8 (s.regs.get 1) := by
  obtain ⟨slot,pos⟩ := spillSlot h.room h.depth
  have link := same (h.space slot.2) (s.regs.get 1)
  refine ⟨slot.1,(tagEdits h.room s g).keep link (.inr ?_)⟩
  rw [pos,basePosition h.room]
  omega

theorem ReadyAt.range (h : ReadyAt s d a g lo hi) (j : Nat) {k : Nat} {w : BitVec (8*k)}
    (word : Read imageBank s.mem (base d + BitVec.ofNat 64 j) k w)
    (low : 64 ≤ j := by decide) (high : j < 106 := by decide) :
    Read imageBank (finalMem s d g) (base d + BitVec.ofNat 64 j) k w := by
  refine ⟨word.1,(tagEdits h.room s g).keep ((spillWrites s d).keep word.2 (.inl ?_)) (.inl ?_)⟩
  · rw [location h.room _ high,basePosition h.room,(spillSlot h.room h.depth).2]
    omega
  rw [location h.room _ high]
  omega

theorem ReadyAt.stackEdits (h : ReadyAt s d a g lo hi) :
    Writes s.mem (finalMem s d g) initStackPA initStackSize := by
  have savedAt := (spillSlot h.room h.depth).2
  have start := basePosition h.room
  have := h.room.upper
  exact ((spillWrites s d).widen (by omega) (by omega)).trans
    ((tagEdits h.room s g).widen (by omega) (by omega))

end M0.Runtime.Kspace.Table.DirectMap.Drop
