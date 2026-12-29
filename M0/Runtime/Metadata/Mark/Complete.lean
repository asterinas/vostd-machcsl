import M0.Runtime.Metadata.Mark.Role
import M0.Runtime.Metadata.Mark.Clip
import M0.Runtime.Metadata.Mark.MetadataPage.Link

/-! Read the final descriptor fields as a classification of every
tracked frame. Vtables distinguish all five constructor instances.
The sentinel and a published reference count cannot coincide. -/
namespace M0.Runtime.Metadata.Mark
open MachCSL M0.Early Allocation Borrow Pools
open Scan (Interval metadata model)
open Cursors (afterMetadata)

set_option maxRecDepth 32768
set_option maxHeartbeats 1100000

def records (b : BootConfig) (m : Memory) (a : PAddr) : Option SegmentKind → Prop
  | none => Slot.Cell b m a
  | some k => Fill.OwnedAt b m a k.vtable

structure Classified (b : BootConfig) (c : Cursors) (m : Memory) : Prop where
  state : ∀ {a}, Slot.Frame b a → records b m a (role b c a)
  usable : ∀ {a}, Slot.Frame b a → (role b c a = none ↔ Unclaimed b c a)
  earlyFrames : ∀ {a}, role b c a = some .early ↔
    (Scan.apUsed b).contains a ∨ (Scan.added b c .low).contains a ∨ (Scan.added b c .high).contains a

variable {b : BootConfig} {c : Cursors} {r : FreeRAM} {m : Memory} {a : PAddr}
    {n : Nat} {s t : State}

private theorem sameWord {v w : PAddr} (left : Report.Word m a 8 v) (right : Report.Word m a 8 w) :
    v = w := (Prod.mk.inj (Option.some.inj (left.symm.trans right))).1

private theorem conflict {v : PAddr} (cell : Slot.Cell b m a) (set : Fill.OwnedAt b m a v) :
    False :=
  (by decide : (-1 : PAddr) ≠ 1) (sameWord cell.unused set.count)

theorem unique {j k : Option SegmentKind} (left : records b m a j) (right : records b m a k) :
    j = k := by
  cases j with
  | none =>
    cases k with
    | none => rfl
    | some => exact False.elim (conflict left right)
  | some j =>
    cases k with
    | none => exact False.elim (conflict right left)
    | some k =>
      have eq : j.vtable = k.vtable := sameWord (Fill.OwnedAt.table left) (Fill.OwnedAt.table right)
      have injective : ∀ i j : SegmentKind, i.vtable = j.vtable → i = j := by
        intro i j
        cases i <;> cases j <;> decide +kernel
      exact congrArg some (injective _ _ eq)

theorem Classified.side (h : Classified b c m) (f : Slot.Frame b a) : Slot.Side b m a := by
  have prev := h.state f
  cases eq : role b c a <;> rw [eq] at prev
  all_goals simp only [records] at prev
  all_goals exact prev.side

theorem Classified.owned (h : Classified b c m) (f : Slot.Frame b a) (k : SegmentKind) :
    Fill.OwnedAt b m a k.vtable ↔ role b c a = some k :=
  ⟨fun live => unique (h.state f) live,fun eq => Eq.mp (congrArg (records b m a) eq) (h.state f)⟩

theorem Classified.unused (h : Classified b c m) (f : Slot.Frame b a) :
    Slot.Cell b m a ↔ role b c a = none :=
  ⟨fun live => unique (h.state f) live,fun eq => Eq.mp (congrArg (records b m a) eq) (h.state f)⟩

theorem Classified.early (h : Classified b c m) (f : Slot.Frame b a) :
    Fill.Owned b m a ↔ (Scan.apUsed b).contains a ∨ (Scan.added b c .low).contains a ∨
      (Scan.added b c .high).contains a :=
  (h.owned f .early).trans h.earlyFrames

theorem Classified.unclaimed (h : Classified b c m) (f : Slot.Frame b a) :
    Slot.Cell b m a ↔ Unclaimed b c a :=
  (h.unused f).trans (h.usable f)

theorem Stock.state (h : Stock b c (.descriptors :: finished b) m)
    (f : Slot.Frame b a) : records b m a (role b c a) := by
  unfold role
  split
  · next hit => exact h.claimed .descriptors (.head _) a hit f
  next notMeta =>
    split
    · next used =>
      obtain ⟨i,mem,hit⟩ := ((model b c).coverage a).mpr ⟨used,notMeta⟩
      exact h.earlier i mem a hit f
    next away =>
      split
      · next hit => exact h.claimed .dtb (by unfold finished; split <;> simp) a hit f
      next notDtb =>
        split
        · next hit => exact h.claimed .kernel (by unfold finished; split <;> simp) a hit f
        next notKernel =>
          split
          · next hit =>
            have active : enabled b .unknown := fun _ => Nat.lt_of_le_of_lt hit.1 hit.2
            exact h.claimed .unknown (by rw [finished,ite_eq_left active]; simp) a hit f
          next notUnknown =>
            apply h.cell _ f
            · intro i member hit
              exact away (((model b c).coverage a).mp ⟨i,member,hit⟩).1
            intro k _
            cases k <;> first | exact notMeta | exact notDtb | exact notKernel | exact notUnknown

theorem Stock.complete (h : Stock b c (.descriptors :: finished b) m)
    (p : Plan b) (supply : Captured.Supply b c r)
    (pages : Cursors.Progress (afterMetadata b) c n) : Classified b c m :=
  ⟨fun f => h.state f,fun f => role_unused p supply pages f,role_early p supply pages⟩

theorem MetadataPage.Complete.classified (h : MetadataPage.Complete b c (finished b) s t)
    (p : Plan b) (supply : Captured.Supply b c r)
    (pages : Cursors.Progress (afterMetadata b) c n) : Classified b c t.mem :=
  h.stock.complete p supply pages

end M0.Runtime.Metadata.Mark
