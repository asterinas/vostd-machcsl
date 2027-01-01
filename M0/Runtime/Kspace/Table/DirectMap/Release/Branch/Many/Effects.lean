import M0.Runtime.Kspace.Table.DirectMap.Release.Branch.Many.Spec

/-! Releasing a lock can only clear its flag. The level byte
is disjoint even when two child entries name the same descriptor. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Release.Branch
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Cursor.Dfs.Start (Slice Depth)
open Cursor.Dfs
open Report (Word)
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 32768
set_option maxHeartbeats 2500000

namespace Many
variable {allow : PAddr → Prop}
variable {b : BootConfig} {s t u v w z : State} {a child q : PAddr} {d i j n : Nat}
    {r : Slice} {f : Bytes} {m m' : Memory}

theorem keepLevel (edit : Edits b d allow m m') (p : Plan b) (top : d ≤ initStackSize)
    (frame : Slot.Frame b q) {level : BitVec 8} (old : Word m (Slot.pa b q 0 + 3) 1 level) :
    Word m' (Slot.pa b q 0 + 3) 1 level := by
  have align := frame.paAligned p 0 (by decide)
  have addr : (Slot.pa b q 0 + 3).toNat = (Slot.pa b q 0).toNat + 3 :=
    Slot.fieldNat (i := 3) align (by decide)
  induction edit with
  | push write below =>
    have after := Nat.le_trans Root.stackBelow (frame.afterDataAt p 0 (by decide))
    exact write.keep old (.inl (by omega))
  | @unlock _ _ a other write _ _ =>
    have al := other.paAligned p 0 (by decide)
    have pos : (Slot.pa b a 0 + 4).toNat = (Slot.pa b a 0).toNat + 4 :=
      Slot.fieldNat (i := 4) al (by decide)
    apply write.keep old
    unfold apart Unlock.flag
    omega
  | seq _ _ first second => exact second (first old)

theorem keepCleared (edit : Edits b d allow m m') (p : Plan b) (top : d ≤ initStackSize)
    (frame : Slot.Frame b q) (old : Word m (Unlock.flag b q) 1 0) :
    Word m' (Unlock.flag b q) 1 0 := by
  induction edit with
  | push write below =>
    have after := Nat.le_trans Root.stackBelow (Unlock.flag_high frame p)
    exact write.keep old (.inl (by omega))
  | @unlock _ _ a _ write clear _ =>
    by_cases eq : Unlock.flag b a = Unlock.flag b q
    · rw [← eq]; exact clear
    have ne := mt BitVec.eq_of_toNat_eq eq
    apply write.keep old
    unfold apart
    omega
  | seq _ _ first second => exact second (first old)

theorem Released.transfer (h : Released b m allow f i)
    (edit : Edits b d allow m m') (p : Plan b) (top : d ≤ initStackSize) :
    Released b m' allow f i := by
  rcases h with leaf | ⟨q,ok,slot,frame,clear⟩
  · exact .inl leaf
  exact .inr ⟨q,ok,slot,frame,keepCleared edit p top frame clear⟩

theorem Loop.start (enter : Enter.Post b s t a d r) (room : Enter.Room d) :
    Loop b s t a d r allow f r.stop :=
  ⟨enter.stack,enter.gp,enter.tp,enter.saved,enter.node,enter.high,enter.low,enter.stride,
    enter.bias,enter.mask,fun _ => ⟨enter.args,
      by rw [enter.current,BitVec.mul_comm]; rfl,
      by rw [enter.following,BitVec.mul_comm]; rfl⟩,
    .push enter.writes (Nat.le_of_eq room.beginAt),fun _ lo hi => False.elim (Nat.not_le_of_gt hi lo)⟩

theorem Loop.finish (cur : Loop b s t a d r allow f r.first) (h : Ready b s a d r allow f) :
    Finish.Ready b s t a d := by
  refine ⟨⟨h.frame,cur.node,cur.edits.has h.safe⟩,h.room.layout,cur.saved,cur.stack,?_,cur.gp,cur.tp⟩
  rw [h.stack,show Enter.bytes.signExtend 64 = BitVec.ofNat 64 112 by decide,
    Enter.sp,Stack.plus,Nat.sub_add_cancel h.room.lower]

theorem Loop.complete (cur : Loop b s t a d r allow f r.first) (h : Ready b s a d r allow f)
    (p : Plan b) (out : Finish.Post b s t u a) : Complete b s u a d r allow f := by
  have edit : Edits b d allow t.mem u.mem := .unlock h.frame out.writes out.unlocked h.parent
  exact ⟨⟨out.toRestored,out.unlocked,.seq cur.edits edit⟩,
    fun i lo hi => (cur.cleared i lo hi).transfer edit p h.room.upper⟩

end Many
end M0.Runtime.Kspace.Table.DirectMap.Release.Branch
