import M0.Runtime.Kspace.Pool.LocalInsert.Prepare

/-! Both ID checks together perform at most one AMOADD. Their only
other writes update the scratch output and the selected ID field. -/
namespace M0.Runtime.Kspace.Pool.LocalInsert
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open FrameAllocator.Insertion
open FrameAllocator.Lists (Model)
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 1600000

structure Reserve (m n : Memory) (base sp : PAddr) (k : Nat) : Prop extends Shape m n where
  keep : ∀ {q len x}, Word m q len x → apart (physical (dst sp)) 16 q len →
    apart ListId.counter 8 q len → apart (field base k 24) 8 q len → Word n q len x

def current (b : BootConfig) (lo : PAddr) (k : Nat) (l : Model) :=
  if Check.issued b lo k (l.tag k) then l.source+1 else l.source

structure Selected (b : BootConfig) (s t : State) (base sp lo : PAddr)
    (k : Nat) (g l : Model) : Prop where
  start : ∃ u, Activated b s u base sp lo k ∧ Probe.Keeps u t ∧ Reserve u.mem t.mem base sp k
  list : t.regs.get 10 = bucketVA base k
  front : t.regs.get 11 = Lists.front (l.heads k)
  tag : t.regs.get 12 = Local.label l k
  label : Word t.mem (field base k 24) 8 (Local.label l k)
  count : Word t.mem ListId.counter 8 (Local.advance g l k).source

variable {b : BootConfig} {s t u v : State} {base sp lo : PAddr} {k : Nat} {g l : Model}
    {m n : Memory} {old source : PAddr} {issued : Bool}

namespace Reserve

theorem probe (h : Check.Post u t base sp k old source issued) : Reserve u.mem t.mem base sp k := by
  obtain ⟨m,n,scratch,write,assign⟩ := h.trace
  exact ⟨(scratch.toShape.trans write.toShape).trans assign.toShape,fun w a b c =>
    assign.keep (write.keep (scratch.keep w a) b) c⟩

theorem extend (r : Reserve m v.mem base sp k) {head id nextId : PAddr}
    (h : Rear.Tagged v t base k head id nextId) : Reserve m t.mem base sp k := by
  obtain ⟨n,write,assign⟩ := h.trace
  exact ⟨(r.toShape.trans write.toShape).trans assign.toShape,fun w a b c =>
    assign.keep (write.keep (r.keep w a b c) b) c⟩

variable (r : Reserve m n base sp k) (h : Ready b s base sp lo k g l)
include r h

theorem saved (w : Callee.Frame.Saved 192 sp s.regs m) : Callee.Frame.Saved 192 sp s.regs n := by
  intro c hc
  have old := w c hc
  have hi := Nat.le_trans (h.stack.bounds hc).2 h.stack.below
  exact ⟨old.1,r.keep old.2 (of_decide_eq_true (List.all_eq_true.mp h.stack.separated _ hc))
    (.inr (Nat.le_trans hi (by decide +kernel)))
    (.inr (Nat.le_trans hi (Nat.le_trans h.table.above (h.table.bounds h.small 24).1)))⟩

theorem descriptor (p : Plan b) {a : PAddr} (f : Slot.Frame b a) : Lists.Copy b m n a := by
  intro j x w ok
  have low := f.afterDataAt p j ok
  have upper : (totalPA base 18).toNat ≤ Input.Tail.apPA.toNat := by
    rw [h.table.last]
    exact Nat.le_trans (Nat.le_add_right _ 8) h.table.below
  exact r.keep w (.inl (Nat.le_trans h.stack.scratch (Nat.le_trans (by decide +kernel) low)))
    (.inl (Nat.le_trans (by decide +kernel) low))
    (.inl (Nat.le_trans (h.table.bounds h.small 24).2 (Nat.le_trans upper low)))

theorem owned (p : Plan b) (old : Enlist.Owned b m lo k) : Enlist.Owned b n lo k := by
  have keep : Lists.Copy b m n lo := r.descriptor h p h.frame
  exact ⟨keep old.first (by decide),keep old.second (by decide),keep old.order (by decide),
    keep old.tag (by decide),keep old.ref (by decide),keep old.vtable (by decide)⟩

theorem listWord (p : Plan b) (a : Activated b s u base sp lo k) (eq : u.mem = m)
    {q x} (w : Word s.mem q 8 x) (low : (physical base).toNat ≤ q.toNat)
    (hi : q.toNat + 8 ≤ (totalPA base 18).toNat + 8) (sep : apart (field base k 24) 8 q 8) :
    Word n q 8 x := by
  subst m
  obtain ⟨t,out,act⟩ := a.result
  obtain ⟨_,push,scratch⟩ := out.trace
  have before := Nat.le_trans h.table.above low
  have early : (totalPA base 18).toNat+8 ≤ Input.Tail.apPA.toNat := by
    rw [h.table.last]
    exact h.table.below
  have skip : apart (physical (dst sp)) 16 q 8 := .inl (Nat.le_trans h.stack.scratch before)
  rw [h.table.last] at hi
  have apartCounter : apart ListId.counter 8 q 8 := by
    have aligned := h.table.counter
    unfold apart Insertion.bytes at aligned
    unfold apart
    omega
  rw [← h.table.last] at hi
  exact r.keep (act.writes.keep (scratch.keep (push.keep w (.inl (Nat.le_trans h.stack.below before)))
    skip) (.inr (Nat.le_trans hi (Nat.le_trans early (h.frame.afterDataAt p 0 (by decide))))))
    skip apartCounter sep

end Reserve

theorem dispatchReady (p : Plan b) (h : Ready b s base sp lo k g l)
    (a : Activated b s u base sp lo k)
    (c : Check.Post u v base sp k (l.tag k) l.source (Check.issued b lo k (l.tag k))) :
    Rear.Inputs b v lo base k (Lists.front (l.heads k)) (Local.label l k)
      (current b lo k l) (reuse b lo k l) := by
  have r := Reserve.probe c
  have bound := h.table.bounds h.small 0
  have head := r.listWord h p a rfl (h.stored.localBucket k h.small).head bound.1
    (Nat.le_trans bound.2 (Nat.le_add_right _ _)) (h.table.pair h.small 24 0)
  obtain ⟨t,out,act⟩ := a.result
  refine ⟨h.small,h.table,(c.keeps 9 (by decide)).trans ((act.keeps 9 (by decide)).trans out.cursor),
    (c.keeps 27 (by decide)).trans ((act.keeps 27 (by decide)).trans out.set),
    (r.owned h p act.owned).order,head,?_,c.count,h.stored.nz k,?_⟩
  · have label := c.label
    by_cases zero : l.tag k = 0#64 <;>
      simp [Local.label,reuse,Check.issued,zero] at label ⊢ <;> exact label
  intro none
  simp only [reuse,Bool.or_eq_false_iff,bne_eq_false_iff_eq] at none
  rw [current,none.1,Local.label,ite_eq_left none.2,ite_eq_right (by decide)]
  exact ⟨rfl,h.room none.2⟩

theorem nextId (b : BootConfig) (lo : PAddr) (k : Nat) (g l : Model) :
    (if reuse b lo k l then current b lo k l else current b lo k l + 1) =
      (Local.advance g l k).source := by
  by_cases zero : l.tag k = 0#64
  · cases on : Check.reached b lo k <;> simp [reuse,current,Check.issued,zero,on,Local.advance]
  simp [reuse,current,Check.issued,zero,Local.advance]

theorem selected (a : Activated b s u base sp lo k)
    (c : Check.Post u v base sp k (l.tag k) l.source (Check.issued b lo k (l.tag k)))
    (d : Rear.Tagged v t base k (Lists.front (l.heads k)) (Local.label l k)
      (if reuse b lo k l then current b lo k l else current b lo k l + 1)) :
    Selected b s t base sp lo k g l :=
  ⟨⟨_,a,fun i ok => (d.keeps i ok).trans (c.keeps i ok),(Reserve.probe c).extend d⟩,
    d.list,d.front,d.tag,d.label,(nextId b lo k g l) ▸ d.count⟩

end M0.Runtime.Kspace.Pool.LocalInsert
