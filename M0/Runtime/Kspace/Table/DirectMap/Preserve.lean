import M0.Runtime.Kspace.Table.DirectMap.Object

/-! Transferring the mapping arguments back to the old scratch
slot does not disturb the cursor at its new stack address. -/
namespace M0.Runtime.Kspace.Table
open MachCSL M0.Early Allocation Metadata Metadata.Borrow
open Report (Word)
open PadIntegral (Read)
open private byte from M0.Runtime.Kspace.Pool.Transfer.Global.Layout

set_option maxRecDepth 32768
set_option maxHeartbeats 1500000

variable {a limit base q va : PAddr} {d n : Nat} {m t : Memory}

theorem Cursor.New.Return.ObjectAt.updateAt {nextVA src lo stop : PAddr}
    {g : Cursor.New.Pack.Guard} (h : ObjectAt m a d src lo stop g base va)
    (start : Read imageBank t (base + 80) 8 nextVA)
    (preserve : ∀ (i : Nat) {sz : Nat} {x : BitVec (8*sz)}, i+sz ≤ 106 → (i+sz ≤ 80 ∨ 88 ≤ i) →
      Word m (physical (base + BitVec.ofNat 64 i)) sz x →
      Word t (physical (base + BitVec.ofNat 64 i)) sz x) :
    ObjectAt t a d src lo stop g base nextVA := by
  have get (i : Nat) {sz : Nat} {x : BitVec (8*sz)}
      (word : Read imageBank m (base + BitVec.ofNat 64 i) sz x) (bound : i+sz ≤ 106 := by decide)
      (outside : i+sz ≤ 80 ∨ 88 ≤ i := by decide) :
      Read imageBank t (base + BitVec.ofNat 64 i) sz x := ⟨word.1,preserve i bound outside word.2⟩
  have selected := g.bound
  refine ⟨fun i hi => get _ (h.tags i hi) (by omega) (by omega),?_,get _ h.guard (by omega) (by omega),get 64 h.token,
    get 72 h.location,start,get 88 h.position,get 96 h.stop,get 104 h.level,
    get 105 h.current⟩
  intro i hi
  obtain ⟨x,word⟩ := h.payload i hi
  exact ⟨x,get _ word (by omega) (by omega)⟩

theorem Cursor.New.Return.Object.update {nextVA : PAddr} (h : Object m a limit d base va)
    (start : Read imageBank t (base + 80) 8 nextVA)
    (preserve : ∀ (i : Nat) {sz : Nat} {x : BitVec (8*sz)}, i+sz ≤ 106 → (i+sz ≤ 80 ∨ 88 ≤ i) →
      Word m (physical (base + BitVec.ofNat 64 i)) sz x →
      Word t (physical (base + BitVec.ofNat 64 i)) sz x) :
    Object t a limit d base nextVA :=
  h.updateAt start preserve

theorem Cursor.New.Return.ObjectAt.keepAt {src lo stop : PAddr} {g : Cursor.New.Pack.Guard}
    (h : ObjectAt m a d src lo stop g base va)
    (preserve : ∀ (i : Nat) {sz : Nat} {x : BitVec (8*sz)}, i+sz ≤ 106 →
      Word m (physical (base + BitVec.ofNat 64 i)) sz x →
      Word t (physical (base + BitVec.ofNat 64 i)) sz x) :
    ObjectAt t a d src lo stop g base va :=
  h.updateAt ⟨h.start.1,preserve 80 (by decide) h.start.2⟩
    (fun i {_} {_} hi _ => preserve i hi)

theorem Cursor.New.Return.Object.keep (h : Object m a limit d base va)
    (preserve : ∀ (i : Nat) {sz : Nat} {x : BitVec (8*sz)}, i+sz ≤ 106 →
      Word m (physical (base + BitVec.ofNat 64 i)) sz x →
      Word t (physical (base + BitVec.ofNat 64 i)) sz x) :
    Object t a limit d base va :=
  h.keepAt preserve

namespace DirectMap

theorem objectKeepAt {src lo stop : PAddr} {g : Cursor.New.Pack.Guard}
    (room : Cursor.Room d)
    (obj : Cursor.New.Return.ObjectAt m a d src lo stop g (Stack.addr d + 48) va)
    (writes : Writes m t q n) (outside : apart q n (physical (Stack.addr d + 48)) 106) :
    Cursor.New.Return.ObjectAt t a d src lo stop g (Stack.addr d + 48) va := by
  apply obj.keepAt
  intro i sz x bound word
  apply writes.keep word
  have start : (physical (Stack.addr d + 48)).toNat = initStackPA.toNat + (d+48) :=
    (room.slot 48).2
  have off : (physical (Stack.addr d + 48 + BitVec.ofNat 64 i)).toNat =
      initStackPA.toNat + (d+48 + i) := by
    rw [show Stack.addr d + 48 = Stack.addr (d+48) from Stack.plus d 48,Stack.plus]
    have := room.upper
    exact (byte _ (by omega)).2.2
  unfold apart at *
  omega

theorem objectKeep (room : Cursor.Room d)
    (obj : Cursor.New.Return.Object m a limit d (Stack.addr d + 48) va)
    (writes : Writes m t q n) (outside : apart q n (physical (Stack.addr d + 48)) 106) :
    Cursor.New.Return.Object t a limit d (Stack.addr d + 48) va :=
  objectKeepAt room obj writes outside

theorem objectAfter (room : Cursor.Room d)
    (obj : Cursor.New.Return.Object m a limit d (Stack.addr d + 48) va)
    (writes : Writes m t (physical (Stack.addr d + 208)) 16) :
    Cursor.New.Return.Object t a limit d (Stack.addr d + 48) va := by
  apply objectKeep room obj writes
  have start : (physical (Stack.addr d + 48)).toNat = initStackPA.toNat + (d+48) :=
    (room.slot 48).2
  have at208 : (physical (Stack.addr d + 208)).toNat = initStackPA.toNat + (d+208) :=
    (room.slot 208).2
  exact .inr (by omega)

end DirectMap
end M0.Runtime.Kspace.Table
