import M0.Runtime.Kspace.Table.DirectMap.PTE.Setup.Spec

/-! The 48-byte installation frame is disjoint from the saved entry,
its output record, the cursor and the mapping argument. -/
namespace M0.Runtime.Kspace.Table.DirectMap.PTE.Setup
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Pool.Transfer
open Iris
open PadIntegral (Read)

set_option maxRecDepth 65536
set_option maxHeartbeats 1950000

variable {s t u v : State} {b : BootConfig} {d n : Nat} {l : Page} {a guard pte idx : PAddr} {m : Memory} {exec : Bool}

variable {old pa va : PAddr} {i : Nat} {q : PAddr} {k : Nat}
open private byte from M0.Runtime.Kspace.Pool.Transfer.Global.Layout

structure Layout (d : Nat) : Prop where
  room : Cursor.Room d
  lower : 304 ≤ d

theorem Ready.layout (h : Ready b s a d l old pa i va exec) : Layout d := ⟨h.room,h.lower⟩

namespace Layout
variable (r : Layout d)
include r

theorem localRoom : Cursor.Room (depth d) := by
  have := r.room.upper
  have := r.room.aligned
  have := r.lower
  unfold depth
  constructor <;> omega

theorem ptr : parent d + (-48) = sp d := by
  have eq : Replace.depth d = depth d + 48 := by
    have := r.lower
    unfold Replace.depth depth
    omega
  rw [parent,eq,← Stack.plus,BitVec.add_assoc]
  exact BitVec.add_zero _

theorem saves : Slots.Area (depth d) 24 24 slots :=
  Slots.area _ _ _ _ r.localRoom.aligned (by have := r.localRoom.upper; omega)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem base : (physical (sp d)).toNat = initStackPA.toNat + depth d :=
  (Slots.slot (depth d) r.localRoom.aligned (by have := r.localRoom.upper; omega)).2

theorem top : (physical (sp d)).toNat + 48 = initStackPA.toNat + Replace.depth d := by
  have hi : initStackPA.toNat + depth d + 48 = initStackPA.toNat + Replace.depth d := by
    have := r.lower
    unfold depth Replace.depth
    omega
  exact (congrArg (· + 48) r.base).trans hi

theorem high : (physical (sp d)).toNat + 48 ≤ initStackPA.toNat + initStackSize := by
  have := r.localRoom.upper
  exact Nat.le_trans (Nat.le_of_eq (congrArg (· + 48) r.base)) (by omega)

theorem before : (physical (sp d)).toNat + 48 ≤ initStackPA.toNat + d := by
  apply Nat.le_trans (Nat.le_of_eq r.top)
  exact Nat.add_le_add_left (Nat.sub_le d 256) _

theorem record {m' : Memory} (h : Replace.Pass.Record m (Replace.depth d) guard pte idx)
    (edit : Writes m m' (physical (sp d)) 48) :
    Replace.Pass.Record m' (Replace.depth d) guard pte idx := by
  have keep (i : Nat) {x : PAddr} (w : Read imageBank m (parent d + BitVec.ofNat 64 i) 8 x)
      (al : i % 8 = 0 := by decide) (hi : i + 8 ≤ 48 := by decide) :
      Read imageBank m' (parent d + BitVec.ofNat 64 i) 8 x := by
    have lift : Cursor.Room (Replace.depth d) := by
      have := r.room.upper
      have := r.room.aligned
      have := r.lower
      unfold Replace.depth
      constructor <;> omega
    have pos := (lift.slot i al (by omega)).2
    exact ⟨w.1,edit.keep w.2 (.inl (Nat.le_trans (Nat.le_of_eq r.top)
      (Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right ..) _) (Nat.le_of_eq pos.symm))))⟩
  exact ⟨keep 24 h.guard,keep 32 h.pte,keep 40 h.slot⟩

theorem descriptor {m' : Memory}
    (h : Read imageBank m (Check.guardAt l d + 8) 8 (Slot.va a 0))
    (edit : Writes m m' (physical (sp d)) 48) :
    Read imageBank m' (Check.guardAt l d + 8) 8 (Slot.va a 0) := by
  have keep (i : Nat) (hi : i ≤ 104)
      (eq : Check.guardAt l d + 8 = Stack.addr d + BitVec.ofNat 64 i) :
      Read imageBank m' (Check.guardAt l d + 8) 8 (Slot.va a 0) := by
    have := r.room.upper
    have pos := (byte (d + i) (by omega)).2.2
    rw [← Stack.plus] at pos
    refine ⟨h.1,edit.keep h.2 (.inl ?_)⟩
    rw [eq,pos]
    exact Nat.le_trans r.before (by omega)
  cases l with
  | base => exact keep 56 (by decide) (by rw [Check.guardAt,BitVec.add_assoc,BitVec.add_assoc]; rfl)
  | large x =>
    cases x
    · exact keep 72 (by decide) (by rw [Check.guardAt,BitVec.add_assoc,BitVec.add_assoc]; rfl)
    · exact keep 88 (by decide) (by rw [Check.guardAt,BitVec.add_assoc,BitVec.add_assoc]; rfl)
    · exact keep 104 (by decide) (by rw [Check.guardAt,BitVec.add_assoc,BitVec.add_assoc]; rfl)

theorem request {m' : Memory} (h : Enter.RequestFor m d l pa exec)
    (edit : Writes m m' (physical (sp d)) 48) : Enter.RequestFor m' d l pa exec := by
  have keep (off : Nat) {n : Nat} {x : BitVec (8*n)}
      (w : Read imageBank m (Stack.addr d + BitVec.ofNat 64 off) n x)
      (small : off ≤ 216 := by decide) :
      Read imageBank m' (Stack.addr d + BitVec.ofNat 64 off) n x := by
    have := r.room.upper
    have pos := (byte (d+off) (by omega)).2.2
    rw [← Stack.plus] at pos
    exact ⟨w.1,edit.keep w.2 (.inl (Nat.le_trans r.before (by rw [pos]; omega)))⟩
  exact ⟨keep 208 h.present,keep 209 h.level,keep 210 h.flags,keep 212 h.kind,keep 216 h.address⟩

end Layout

namespace Post
variable (out : Post s t a d l old i)
include out

theorem above {x : BitVec (8*n)} (room : Cursor.Room d) (word : Word s.mem q n x)
    (high : initStackPA.toNat + Replace.depth d ≤ q.toNat) : Word t.mem q n x :=
  out.writes.keep word (.inl (Nat.le_trans (Nat.le_of_eq (Layout.top ⟨room,out.lower⟩)) high))

theorem keep {x : BitVec (8*n)} (room : Cursor.Room d) (word : Word s.mem q n x)
    (high : Input.Tail.apPA.toNat ≤ q.toNat) : Word t.mem q n x :=
  out.writes.keep word (.inl (Nat.le_trans (Layout.high ⟨room,out.lower⟩)
    (Nat.le_trans (by decide +kernel) high)))

theorem held {limit : PAddr} (p : Plan b) (room : Cursor.Room d) (h : Cursor.Lock.Held b s.mem a limit) :
    Cursor.Lock.Held b t.mem a limit :=
  h.keep p out.writes (Layout.high ⟨room,out.lower⟩)

theorem request (room : Cursor.Room d) (h : Enter.RequestFor s.mem d l pa exec) :
    Enter.RequestFor t.mem d l pa exec :=
  Layout.request ⟨room,out.lower⟩ h out.writes

end Post

end M0.Runtime.Kspace.Table.DirectMap.PTE.Setup
