import M0.Runtime.Kspace.Pool.LocalInsert.Spec
import M0.Runtime.Kspace.Pool.LocalInsert.Splice

/-! Link descriptor activation to the probe. The LR/SC and stores
leave every list ID intact, including the ID on the queried buddy.
No zero payload hypothesis is needed on the transferred descriptor. -/
namespace M0.Runtime.Kspace.Pool.LocalInsert
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open FrameAllocator.Insertion
open FrameAllocator.Lists (Model)
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 1600000

structure Activated (b : BootConfig) (s u : State) (base sp lo : PAddr) (k : Nat) : Prop where
  result : ∃ t, Entry.Post s t lo base sp k ∧ Enlist.Post b t u lo k

variable {b : BootConfig} {s t u : State} {base sp lo : PAddr} {k : Nat} {g l : Model}

namespace Ready
variable (h : Ready b s base sp lo k g l)
include h

theorem entryReady : Entry.Ready s lo base sp k :=
  ⟨h.ptr,h.set,h.addr,h.order,Nat.lt_trans h.small (by decide),h.aligned,h.space,h.stack⟩

theorem activateReady (p : Plan b) (out : Entry.Post s t lo base sp k) :
    Activate.Ready b t lo k := by
  obtain ⟨m,push,dstWrite⟩ := out.trace
  refine ⟨h.frame,h.released.keep (push.toShape.trans dstWrite.toShape) ?_,
    out.cursor,out.addr,out.unused,out.order⟩
  intro j x w hj
  have hi : initRoPA.toNat ≤ (Slot.pa b lo j).toNat :=
    Nat.le_trans (by decide +kernel) (h.frame.afterDataAt p j hj)
  exact dstWrite.keep (push.keep w (.inl (Nat.le_trans h.stack.below hi)))
    (.inl (Nat.le_trans h.stack.scratch hi))

theorem checkReady (p : Plan b) (a : Activated b s u base sp lo k) :
    Check.Ready b u lo base sp k (l.tag k) l.source := by
  obtain ⟨t,out,act⟩ := a.result
  obtain ⟨m,push,scratch⟩ := out.trace
  have keep {q x} (w : Word s.mem q 8 x) (low : initRoPA.toNat ≤ q.toNat)
      (sep : apart (Slot.pa b lo 0) 56 q 8) : Word u.mem q 8 x :=
    act.writes.keep (scratch.keep (push.keep w (.inl (Nat.le_trans h.stack.below low)))
      (.inl (Nat.le_trans h.stack.scratch low))) sep
  have globals {q x} (w : Word s.mem q 8 x)
      (low : initRoPA.toNat ≤ q.toNat := by decide +kernel)
      (hi : q.toNat+8 ≤ Input.Tail.apPA.toNat := by decide +kernel) : Word u.mem q 8 x :=
    keep w low (.inr (Nat.le_trans hi (h.frame.afterDataAt p 0 (by decide))))
  have label := h.table.bounds h.small 24
  have upper : (totalPA base 18).toNat ≤ Input.Tail.apPA.toNat := by
    rw [h.table.last]
    exact Nat.le_trans (Nat.le_add_right _ 8) h.table.below
  refine ⟨⟨(act.keeps 18 (by decide)).trans out.order,act.pool.trans out.set,
    (act.keeps 27 (by decide)).trans out.set,h.small⟩,
    (act.keeps 2 (by decide)).trans out.spAt,(act.keeps 9 (by decide)).trans out.cursor,
    (act.keeps 19 (by decide)).trans out.bytes,h.frame,⟨globals h.pub.beginAt,globals h.pub.endAt⟩,
    fun hit => act.writes.has (out.space hit),h.stack,h.table,?_,
    globals (h.stored.localBucket k h.small).label (Nat.le_trans h.table.above label.1)
      (Nat.le_trans label.2 upper),globals (h.stored.shared ▸ h.stored.source),h.room⟩
  intro probe frame
  obtain ⟨v,w,diff⟩ := h.stored.different frame h.small (h.away probe)
  refine ⟨_,keep w (Nat.le_trans (by decide +kernel) (frame.afterDataAt p 7 (by decide))) ?_,diff⟩
  by_cases eq : lo = Buddy.buddyAddr lo k
  · rw [← eq,apart,h.frame.pa_eq p 0 (by decide),h.frame.pa_eq p 7 (by decide)]
    omega
  have disjoint := PushFront.distinct p h.frame frame eq 7
  unfold apart at disjoint ⊢
  omega

end Ready

theorem Activated.saved (p : Plan b) (h : Ready b s base sp lo k g l)
    (a : Activated b s u base sp lo k) : Callee.Frame.Saved 192 sp s.regs u.mem := by
  obtain ⟨t,out,act⟩ := a.result
  intro c hc
  have w := out.saved c hc
  have hi := h.stack.bounds hc
  exact ⟨w.1,act.writes.keep w.2 (.inr (Nat.le_trans hi.2
    (Nat.le_trans h.stack.below (Nat.le_trans (by decide +kernel)
      (h.frame.afterDataAt p 0 (by decide))))))⟩

theorem start [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (p : Plan b) (access : Mapped.Access cpu cfg K)
    (dyn : ∀ {y}, Slot.Frame b y → ∀ i, i < 8 →
      Claim.Dynamic cpu cfg K (Slot.va y i) (Slot.pa b y i))
    (h : Ready b s base sp lo k g l) :
    ∃ u, Binary.path phys K cpu cfg entry (s.own cpu)
      (Entry.rows entry front ++ Activate.rows (entry+76) activate)
      (entry+120) (u.own cpu) ∧ Activated b s u base sp lo k := by
  obtain ⟨t,exec,out⟩ := Entry.path cpu hc bank access frontLinked h.entryReady h.pub h.frame
  have ready := h.activateReady p out
  have claim := Activate.path cpu hc bank access (dyn h.frame) activateLinked ready
  exact ⟨_,exec.append claim,⟨_,out,Activate.post activate.upper p ready⟩⟩

end M0.Runtime.Kspace.Pool.LocalInsert
