import M0.Runtime.Kspace.Pool.LocalInsert.Reserve

/-! Convert the exact write footprints to the splice precondition.
The counter and label may have changed in either reservation path.
No prior node in this bucket is retagged. -/
namespace M0.Runtime.Kspace.Pool.LocalInsert
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open FrameAllocator.Insertion
open FrameAllocator.Lists (Model)
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 1750000

variable {b : BootConfig} {s t u : State} {base sp lo x : PAddr} {k : Nat} {g l : Model}
    {n : Memory}

theorem Ready.oldHead (h : Ready b s base sp lo k g l)
    (hit : (l.heads k).head? = some x) : x ∈ l.heads k ∧ Slot.Frame b x := by
  have mem : x ∈ l.heads k := by
    cases eq : l.heads k with
    | nil => rw [eq] at hit; contradiction
    | cons a ys => rw [eq] at hit; cases hit; exact List.mem_cons_self
  obtain ⟨_,_,node⟩ := (h.stored.localBucket k h.small).chain.get mem
  exact ⟨mem,node.frame⟩

theorem Ready.labelBefore (h : Ready b s base sp lo k g l) :
    (field base k 24).toNat + 8 ≤ Input.Tail.apPA.toNat := by
  apply Nat.le_trans (h.table.bounds h.small 24).2
  rw [h.table.last]
  exact Nat.le_trans (Nat.le_add_right _ 8) h.table.below

theorem Ready.headBounds (h : Ready b s base sp lo k g l) :
    (physical base).toNat ≤ (header base k).toNat ∧
    (header base k).toNat + 32 ≤ (totalPA base 18).toNat := by
  have small := h.small
  rw [h.table.headerAt k small,h.table.last]
  omega

namespace Selected
variable (out : Selected b s t base sp lo k g l)
include out

theorem regs : t.regs.get 2 = sp ∧ t.regs.get 3 = s.regs.get 3 := by
  obtain ⟨u,active,keep,_⟩ := out.start
  obtain ⟨_,enter,act⟩ := active.result
  exact ⟨(keep 2 (by decide)).trans ((act.keeps 2 (by decide)).trans enter.spAt),
    (keep 3 (by decide)).trans ((act.keeps 3 (by decide)).trans enter.gp)⟩

variable (p : Plan b) (h : Ready b s base sp lo k g l)
include h p

theorem saved : Callee.Frame.Saved 192 sp s.regs t.mem := by
  obtain ⟨_,active,_,r⟩ := out.start
  exact r.saved h (active.saved p h)

theorem ready : Rear.Ready b t base lo k (Local.label l k) l.amount (l.heads k) := by
  obtain ⟨u,active,keep,r⟩ := out.start
  have old := h.stored.localBucket k h.small
  have fields {off x} (w : Word s.mem (field base k off) 8 x) (ok : off ∈ offsets)
      (sep : apart 24 8 off 8) : Word t.mem (field base k off) 8 x := by
    have bound := h.table.bounds h.small off ok
    exact r.listWord h p active rfl w bound.1 (Nat.le_trans bound.2 (Nat.le_add_right _ 8))
      (h.table.pair h.small 24 off (by decide) ok sep)
  have amount := r.listWord h p active rfl h.stored.localAmount
    (by rw [h.table.last]; omega) (Nat.le_refl _) (.inl (h.table.bounds h.small 24).2)
  obtain ⟨v,enter,act⟩ := active.result
  have absent := h.stored.absent h.released.unlinked h.small
  refine ⟨⟨h.table,h.small,h.frame,h.aligned,absent,r.owned h p act.owned,
    ⟨fields old.head (by decide) (by decide),fields old.tail (by decide) (by decide),
      fields old.length (by decide) (by decide),out.label,old.nodup,?_⟩,
    amount⟩,(keep 9 (by decide)).trans ((act.keeps 9 (by decide)).trans enter.cursor),
    out.list,out.front,out.tag,(keep 19 (by decide)).trans ((act.keeps 19 (by decide)).trans enter.bytes),
    (keep 27 (by decide)).trans ((act.keeps 27 (by decide)).trans enter.set)⟩
  unfold Local.label
  split
  · rename_i zero
    rw [h.stored.localLive.vacant k h.small zero]; trivial
  apply old.chain.transport
  intro a hit frame j x w ok
  have sep := PushFront.distinct p h.frame frame (fun eq => absent (eq.symm ▸ hit)) j ok
  have hi := Nat.le_trans (by decide +kernel : initRoPA.toNat ≤ Input.Tail.apPA.toNat)
    (frame.afterDataAt p j ok)
  obtain ⟨_,push,scratch⟩ := enter.trace
  exact r.descriptor h p frame (act.writes.keep (scratch.keep (push.keep w
    (.inl (Nat.le_trans h.stack.below hi))) (.inl (Nat.le_trans h.stack.scratch hi)))
    (by unfold apart at sep ⊢; omega)) ok

omit p in
theorem effect (edit : Splice.Effect b t.mem n base lo 18 k (l.heads k)) :
    Effect b s.mem n base sp lo k (l.heads k) := by
  obtain ⟨_,active,_,r⟩ := out.start
  obtain ⟨_,enter,act⟩ := active.result
  obtain ⟨_,push,scratch⟩ := enter.trace
  refine ⟨((((push.toShape.trans scratch.toShape).trans act.writes.toShape).trans
    r.toShape).trans edit.toShape),?_⟩
  intro q len x w first dst counter head amount frame prev
  have above := h.table.slot h.small 24
  apply edit.keep _ head amount frame prev
  apply r.keep _ dst counter (by unfold apart at head ⊢; omega)
  exact act.writes.keep (scratch.keep (push.keep w first) dst)
    (by unfold apart at frame ⊢; omega)

omit out in
theorem early (edit : Splice.Effect b t.mem n base lo 18 k (l.heads k))
    {q x} (w : Word t.mem q 8 x) (low : q.toNat + 8 ≤ initRoPA.toNat) : Word n q 8 x := by
  have baseAt := Nat.le_trans low h.table.above
  refine edit.keep w (.inr (Nat.le_trans baseAt h.headBounds.1)) (.inr ?_)
    (.inr (Nat.le_trans low (Nat.le_trans (by decide +kernel)
      (h.frame.afterDataAt p 0 (by decide))))) ?_
  · rw [h.table.last]; omega
  intro a hit
  exact .inr (Nat.le_trans low (Nat.le_trans (by decide +kernel)
    ((h.oldHead hit).2.afterDataAt p 1 (by decide))))

theorem stack (edit : Splice.Effect b t.mem n base lo 18 k (l.heads k)) :
    Callee.Frame.Saved 192 sp s.regs n := by
  intro c hc
  have word := out.saved p h c hc
  exact ⟨word.1,early p h edit word.2 (Nat.le_trans (h.stack.bounds hc).2 h.stack.below)⟩

theorem counter (edit : Splice.Effect b t.mem n base lo 18 k (l.heads k)) :
    Word n ListId.counter 8 (Local.advance g l k).source := by
  have sep := h.table.counter
  have bound := h.headBounds
  rw [h.table.last] at bound
  unfold apart Insertion.bytes at sep
  refine edit.keep out.count (by unfold apart; omega) (by rw [apart,h.table.last]; omega)
    (.inr (Nat.le_trans (by decide +kernel) (h.frame.afterDataAt p 0 (by decide)))) ?_
  intro a hit
  exact .inr (Nat.le_trans (by decide +kernel) ((h.oldHead hit).2.afterDataAt p 1 (by decide)))

end Selected
end M0.Runtime.Kspace.Pool.LocalInsert
