import M0.Runtime.Kspace.Table.Boot.Linear.AfterSecond

/-! A cursor that descends keeps the upper guards. Only the live
level, the slots where a callback published a child and the current
VA can change. In particular, an inactive slot keeps its actual
payload even when that payload was not initially zero. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open DirectMap
open Report (Word)
open PadIntegral (Read)

set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

variable {b : BootConfig} {t z w j v : State} {a word q : PAddr}
    {img : Image} {r : FreeRAM} {m n : Memory} {k : Nat}

namespace TailGuards

abbrev base := Stack.addr cursorDepth + 48

/-- The caller's root slot and cursor, excluding the VA field changed by move_forward. -/
abbrev OutsideVA (q : PAddr) (k : Nat) :=
  initStackPA.toNat + cursorDepth ≤ q.toNat ∧
  q.toNat + k ≤ initStackPA.toNat + (cursorDepth + 48 + 106) ∧
  apart (physical (base + 80)) 8 q k

/-- Untouched part of the cursor after one or two descents. -/
abbrev Original (b : BootConfig) (q : PAddr) (k : Nat) :=
  OutsideVA q k ∧ apart (physical (base + 104)) 1 q k ∧
  apart (physical (base + 16)) 16 q k ∧
  (2^21 ≤ b.limit.toNat % 2^30 ∨ apart (physical (base + 0)) 16 q k)

def Preserved (m n : Memory) :=
  ∀ {q k val}, Word m q k val → OutsideVA q k → Word n q k val

structure SlotAt (m : Memory) (a : PAddr) (l : Page) : Prop where
  active : Read imageBank m (base + Check.slotOffset l) 8 1
  descriptor : Read imageBank m (base + Check.slotOffset l + 8) 8 (Slot.va a 0)

theorem SlotAt.keep {l : Page} (slot : SlotAt m a l) (copy : Preserved m n) :
    SlotAt n a l := by
  have safe : OutsideVA (physical (base + Check.slotOffset l)) 8 ∧
      OutsideVA (physical (base + Check.slotOffset l + 8)) 8 := by
    cases l with
    | base => decide +kernel
    | large depth => cases depth <;> decide +kernel
  exact ⟨⟨slot.active.1,copy slot.active.2 safe.1⟩,
    ⟨slot.descriptor.1,copy slot.descriptor.2 safe.2⟩⟩

/-- Descent changes only the first two guards and the live level. -/
theorem originalHigh (low : (physical (base + 32)).toNat ≤ q.toNat)
    (inside : OutsideVA q k) (sep : apart (physical (base + 104)) 1 q k) : Original b q k :=
  ⟨inside,sep,.inl (Nat.le_trans (by decide +kernel) low),
    .inr (.inl (Nat.le_trans (by decide +kernel) low))⟩

end TailGuards

open TailGuards

structure TailGuards (b : BootConfig) (m : Memory) (r : FreeRAM) (a : PAddr) : Prop where
  small : Cursor.wide b.limit = false
  rootSlot : RootSlot m a
  source : ∃ old, Cursor.New.Return.Object old (a+4096) b.limit cursorDepth base
      (direct (offset (count b))) ∧
    ∀ {va k val}, Read imageBank old va k val → Original b (physical va) k → Read imageBank m va k val
  second : SlotAt m (newPage b r a) (.large .second)
  lower : ¬ 2^21 ≤ b.limit.toNat % 2^30 → SlotAt m (nestedPage b r a) .base

namespace TailGuards

theorem keep (h : TailGuards b m r a) (copy : Preserved m n) : TailGuards b n r a := by
  obtain ⟨old,obj,read⟩ := h.source
  exact ⟨h.small,copy h.rootSlot (by decide +kernel),
    ⟨old,obj,fun prior whereAt => ⟨prior.1,copy (read prior whereAt).2 whereAt.1⟩⟩,
    h.second.keep copy,fun short => (h.lower short).keep copy⟩

theorem medium (obj : Cursor.New.Return.Object t.mem (a+4096) b.limit cursorDepth base
      (direct (offset (count b))))
    (small : Cursor.wide b.limit = false)
    (post : Resume.Post t z base (Slot.va (newPage b r a) 0) .third)
    (enough : 2^21 ≤ b.limit.toNat % 2^30) (root : RootSlot t.mem a) : TailGuards b z.mem r a := by
  obtain ⟨_,level,guard⟩ := post.writes
  exact ⟨small,(root.after level).after guard,
    ⟨t.mem,obj,fun prev ok => ⟨prev.1,guard.keep (level.keep prev.2 ok.2.1) ok.2.2.1⟩⟩,
    ⟨post.active,post.ptr⟩,fun no => False.elim (no enough)⟩

theorem nested (obj : Cursor.New.Return.Object t.mem (a+4096) b.limit cursorDepth base
      (direct (offset (count b))))
    (small : Cursor.wide b.limit = false)
    (post : Resume.Post t z base (Slot.va (newPage b r a) 0) .third)
    (deep : Deeper b z w (newPage b r a)) (attached : Reattached img b w j r a word)
    (step : Resume.Post j v base (Slot.va (nestedPage b r a) 0) .second)
    (short : ¬ 2^21 ≤ b.limit.toNat % 2^30) (root : RootSlot t.mem a) : TailGuards b v.mem r a := by
  obtain ⟨_,level,guard⟩ := post.writes
  obtain ⟨_,level',guard'⟩ := step.writes
  have inFrame : Read imageBank z.mem (Stack.addr cursorDepth) 8 (Slot.va a 0) :=
    ⟨cursorRoom.base.1.1,(root.after level).after guard⟩
  have saved : RootSlot j.mem a := (attached.read deep inFrame).2
  refine ⟨small,(saved.after level').after guard',⟨t.mem,obj,?_⟩,?_,fun _ => ⟨step.active,step.ptr⟩⟩
  · intro q k val old ok
    have low := Nat.le_trans (by decide +kernel : (physical entrySP).toNat + 24 ≤
      initStackPA.toNat + cursorDepth) ok.1.1
    have high := Nat.le_trans ok.1.2.1 (by decide +kernel :
      initStackPA.toNat + (cursorDepth+48+106) ≤ initStackPA.toNat + initStackSize)
    have saved := attached.read deep ⟨old.1,guard.keep (level.keep old.2 ok.2.1) ok.2.2.1⟩ low high
    exact ⟨old.1,guard'.keep (level'.keep saved.2 ok.2.1) (ok.2.2.2.resolve_left short)⟩
  have tag := attached.read deep post.active
  have ptr := attached.read deep post.ptr
  exact ⟨⟨tag.1,guard'.keep (level'.keep tag.2 (by decide +kernel)) (by decide +kernel)⟩,
    ⟨ptr.1,guard'.keep (level'.keep ptr.2 (by decide +kernel)) (by decide +kernel)⟩⟩

variable (h : TailGuards b m r a)
include h

theorem origin : Read imageBank m (base + 88) 8 (direct 0) := by
  obtain ⟨_,obj,copy⟩ := h.source
  exact copy obj.position (originalHigh (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem stop : Read imageBank m (base + 96) 8 (direct b.limit) := by
  obtain ⟨_,obj,copy⟩ := h.source
  exact copy obj.stop (originalHigh (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem token : Read imageBank m (base + 64) 8 (Stack.addr cursorDepth + 327) := by
  obtain ⟨_,obj,copy⟩ := h.source
  exact copy obj.token (originalHigh (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem location : Read imageBank m (base + 72) 8 Cursor.location := by
  obtain ⟨_,obj,copy⟩ := h.source
  exact copy obj.location (originalHigh (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem parent : SlotAt m (a+4096) (.large .third) := by
  obtain ⟨_,obj,copy⟩ := h.source
  have old := Check.Guard.ofObject obj
  rw [DirectMap.first,h.small] at old
  exact ⟨copy old.active (originalHigh (by decide +kernel) (by decide +kernel) (by decide +kernel)),
    copy old.descriptor (originalHigh (by decide +kernel) (by decide +kernel) (by decide +kernel))⟩

theorem vacant (enough : 2^21 ≤ b.limit.toNat % 2^30) :
    Read imageBank m (base + 0) 8 0 ∧ ∃ v, Read imageBank m (base + 8) 8 v := by
  obtain ⟨_,obj,copy⟩ := h.source
  have tag := obj.tag 0 (by decide)
  rw [Cursor.New.Pack.active,Cursor.New.Pack.selected,h.small] at tag
  obtain ⟨v,data⟩ := obj.payload 0 (by decide)
  exact ⟨copy tag ⟨by decide +kernel,by decide +kernel,by decide +kernel,.inl enough⟩,
    v,copy data ⟨by decide +kernel,by decide +kernel,by decide +kernel,.inl enough⟩⟩

end TailGuards

end M0.Runtime.Kspace.Table.Boot.Linear
