import M0.Runtime.Kspace.Table.DirectMap.Release.Branch.Follow
import M0.Runtime.Kspace.Table.DirectMap.Release.Link

/-! The recursive release writes only below the calling stack pointer
and to lock bytes in live descriptors. In particular the caller can
recover its spilled registers after an arbitrary number of descents. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Release.Branch
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Cursor.Dfs.Start (Slice Depth)
open Cursor.Dfs
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 32768
set_option maxHeartbeats 2500000

variable {b : BootConfig} {s t u v w : State} {a child : PAddr} {d i : Nat} {r : Slice} {f : Bytes}

variable {m n q : Memory} {k : Nat} {allow : PAddr → Prop}

/-- The recursive caller records which descriptors can be unlocked.
The same restriction applies at every nested return. -/
inductive Edits (b : BootConfig) (d : Nat) (allow : PAddr → Prop) : Memory → Memory → Prop
  | push {m n : Memory} {addr : PAddr} (write : Writes m n addr 112)
      (below : addr.toNat + 112 ≤ initStackPA.toNat + d) : Edits b d allow m n
  | unlock {m n : Memory} {a : PAddr} (frame : Slot.Frame b a)
      (write : Writes m n (Unlock.flag b a) 1)
      (clear : Report.Word n (Unlock.flag b a) 1 0) (ok : allow a) : Edits b d allow m n
  | seq {m n q : Memory} (first : Edits b d allow m n) (second : Edits b d allow n q) : Edits b d allow m q

theorem Edits.raise (edit : Edits b k allow m n) (le : k ≤ d) : Edits b d allow m n := by
  induction edit with
  | push write below => exact .push write (by omega)
  | unlock frame write clear ok => exact .unlock frame write clear ok
  | seq _ _ one two => exact .seq one two

theorem Edits.has (edit : Edits b d allow m n) {addr : PAddr} (old : Has m addr k) : Has n addr k := by
  induction edit with
  | push write _ | unlock _ write _ _ => exact write.has old
  | seq _ _ one two => exact two (one old)

theorem Edits.keep (edit : Edits b d allow m n) (p : Plan b) {addr : PAddr} {value : BitVec (8*k)}
    (old : Report.Word m addr k value) (low : initStackPA.toNat + d ≤ addr.toNat)
    (high : addr.toNat + k ≤ Input.Tail.apPA.toNat) : Report.Word n addr k value := by
  induction edit with
  | push write below => exact write.keep old (.inl (by omega))
  | unlock frame write _ _ => exact write.keep old (.inr (Nat.le_trans high (Unlock.flag_high frame p)))
  | seq _ _ one two => exact two (one old)

theorem Edits.saved (edit : Edits b (d-112) allow m n) (p : Plan b) (room : Enter.Room d)
    (h : Callee.Frame.Saved Enter.bytes (Enter.sp d) s.regs m) :
    Callee.Frame.Saved Enter.bytes (Enter.sp d) s.regs n := by
  intro c hit
  have pos := of_decide_eq_true (List.all_eq_true.mp room.saved.bounds _ (List.mem_map_of_mem hit))
  have start := room.saved.start
  have endAt := Nat.le_trans room.below Root.stackBelow
  have high := room.upper
  have first := room.beginAt
  refine ⟨(h c hit).1,edit.keep p (h c hit).2 ?_ ?_⟩
  · change _ ≤ (physical (Pool.Transfer.Slots.addr (d-112) c)).toNat
    omega
  change (physical (Pool.Transfer.Slots.addr (d-112) c)).toNat + 8 ≤ _
  have := room.lower
  omega

structure Returned (b : BootConfig) (s t : State) (a : PAddr) (d : Nat)
    (allow : PAddr → Prop := fun _ => True) : Prop extends
    Cursor.Dfs.Empty.Restored s t where
  unlocked : Report.Word t.mem (Unlock.flag b a) 1 0
  edits : Edits b d allow s.mem t.mem

theorem ofLeaves (frame : Slot.Frame b a) (room : Enter.Room d)
    (out : Release.Post b s t a d r) (ok : allow a) : Returned b s t a d allow := by
  obtain ⟨_,push,unlock⟩ := out.writes
  exact ⟨out.restored,out.unlocked,
    .seq (.push push (Nat.le_of_eq room.beginAt)) (.unlock frame unlock out.unlocked ok)⟩

end M0.Runtime.Kspace.Table.DirectMap.Release.Branch
