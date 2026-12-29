import M0.Runtime.Metadata.Construct.Effects

/-! The segment result restores the caller and contains every frame
of its input. Descriptors outside that half-open range preserve their
previous status, whether fresh or already owned. -/
namespace M0.Runtime.Metadata.Construct.PostAt
open MachCSL M0.Early Allocation Borrow
open FrameMeta (metaSP)
open Scan (Interval)
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 1000000

variable {q : SegmentKind} {dst value : PAddr} {b : BootConfig} {x : Interval} {s t : State} {a : PAddr}

theorem shape (h : PostAt q dst b x s t) : Shape s.mem t.mem := by
  obtain ⟨_,_,push,fill,_,ret⟩ := h.trace
  exact (push.toShape.trans fill.toShape).trans ret.writes.toShape

theorem space (h : PostAt q dst b x s t) : Walk.StackSpace t.mem := by
  obtain ⟨_,_,_,_,_,ret⟩ := h.trace
  exact ret.space

theorem ok (h : PostAt q dst b x s t) : PadIntegral.Read imageBank t.mem (dst) 1 0 := by
  obtain ⟨_,_,_,_,_,ret⟩ := h.trace
  exact ret.ok

theorem lo (h : PostAt q dst b x s t) : PadIntegral.Read imageBank t.mem (dst+8) 8 x.lo := by
  obtain ⟨_,_,_,_,_,ret⟩ := h.trace
  exact ret.lo

theorem hi (h : PostAt q dst b x s t) : PadIntegral.Read imageBank t.mem (dst+16) 8 x.hi := by
  obtain ⟨_,_,_,_,_,ret⟩ := h.trace
  exact ret.hi

theorem regs (h : PostAt q dst b x s t) (d : BitVec 5)
    (hd : d ∈ [1,2,3,8,9,18,19,20,21,22,23,24,25,26,27] := by decide) :
    t.regs.get d = s.regs.get d := by
  obtain ⟨_,_,_,_,gp,ret⟩ := h.trace
  by_cases eq : d = 3
  · subst d
    exact ret.gp.trans gp
  apply ret.regs
  simp only [List.mem_cons,List.not_mem_nil,eq,false_or] at hd ⊢
  exact hd

theorem keep {n : Nat} {v : BitVec (8*n)} (h : PostAt q dst b x s t)
    (p : Plan b) (old : Word s.mem a n v)
    (push : apart (physical (Unused.sp+24)) 104 a n := by decide +kernel)
    (spill : apart (physical Unused.sp) 8 a n := by decide +kernel)
    (result : apart (physical dst) 24 a n := by decide +kernel)
    (before : a.toNat+n ≤ Input.Tail.apPA.toNat := by decide +kernel) :
    Word t.mem a n v := by
  obtain ⟨_,_,pre,body,_,ret⟩ := h.trace
  exact ret.keep (body.data p h.span (Nat.le_refl _) (pre.keep old push) spill before) result

theorem cell (h : PostAt q dst b x s t) (p : Plan b) (f : Slot.Frame b a) (off : ¬x.contains a)
    (old : Slot.Cell b s.mem a) : Slot.Cell b t.mem a := by
  obtain ⟨_,_,pre,body,_,ret⟩ := h.trace
  apply ret.cell p f
  apply body.cell p h.span (Nat.le_refl _) f
  · intro d _ hd eq
    exact off (eq ▸ h.span.inside hd)
  exact old.keep pre (f.below p)

private theorem afterReturn {u : State} (ret : ReturnSegment.PostAt dst s.regs u t x)
    (p : Plan b) (f : Slot.Frame b a) (old : Fill.OwnedAt b u.mem a value) :
    Fill.OwnedAt b t.mem a value :=
  old.keep ret.writes (f.below p (by rcases ret.dest with rfl | rfl <;> decide +kernel))

theorem occupied (h : PostAt q dst b x s t) (p : Plan b) : OccupiedAt b x t.mem q.vtable := by
  obtain ⟨_,_,_,body,_,ret⟩ := h.trace
  intro a hit f
  obtain ⟨j,hj,eq⟩ := h.span.locate hit f.aligned
  apply afterReturn ret p f
  rw [← eq]
  exact body.filled j (Nat.zero_le _) hj

theorem retain (h : PostAt q dst b x s t) (p : Plan b) (f : Slot.Frame b a) (off : ¬x.contains a)
    (old : Fill.OwnedAt b s.mem a value) : Fill.OwnedAt b t.mem a value := by
  obtain ⟨_,_,pre,body,_,ret⟩ := h.trace
  apply afterReturn ret p f
  apply body.retain p h.span (Nat.le_refl _) f
  · intro d _ hd eq
    exact off (eq ▸ h.span.inside hd)
  exact old.keep pre (f.below p)

end M0.Runtime.Metadata.Construct.PostAt
