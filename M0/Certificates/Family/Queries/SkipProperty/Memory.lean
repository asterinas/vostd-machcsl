import M0.Certificates.Family.Queries.SkipProperty.Spec

/-! Keep the caller's stream words separate from both save areas, UTF-8 spills and all four return words. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipProperty
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr Source Word Frame Writable storeStep saved)
open SkipReturn (Slot assign)
open SkipEnter (Position)
open SkipEnter.Properties (Input Live Protected resume Parse)
set_option maxHeartbeats 6800000
set_option maxRecDepth 65536

variable [Stack.Window] {mask : Mask} {d : Data} {dt : File}
  {s t : Model} {cs xs ys zs : Cells} {sp cur a : PAddr} {r : Regs}
  {j k len stop limit : Nat} {key : Fdt.Name} {v : Value} {abi : ABI}

open private M0.Runtime.Reloc.Family.Queries.SkipReturn.putSelf from M0.Certificates.Family.Queries.SkipReturn.Memory

structure Restore (xs : Cells) (sp : PAddr) (abi : ABI) : Prop where
  ra : Slot xs (frame sp+56) (.lit abi.ra)
  s0 : Slot xs (frame sp+48) abi.s0
  s1 : Slot xs (frame sp+40) abi.s1
  s2 : Slot xs (frame sp+32) abi.s2

private theorem Area.slotsLive (area : Area d sp cur abi) :
    Restore (spill cs sp abi) sp abi := by
  obtain ⟨_,a,b,c,_⟩ := area.slots
  unfold spill
  constructor
  · refine Slot.put (Slot.put (Slot.put
      (M0.Runtime.Reloc.Family.Queries.SkipReturn.putSelf area.ra) _ ?_) _ ?_) _ ?_
    all_goals simp only [Cell.disjoint,Bool.or_eq_true,decide_eq_true_eq]; omega
  · refine Slot.put (Slot.put (M0.Runtime.Reloc.Family.Queries.SkipReturn.putSelf area.s0) _ ?_) _ ?_
    all_goals simp only [Cell.disjoint,Bool.or_eq_true,decide_eq_true_eq]; omega
  · refine Slot.put (M0.Runtime.Reloc.Family.Queries.SkipReturn.putSelf area.s1) _ ?_
    simp only [Cell.disjoint,Bool.or_eq_true,decide_eq_true_eq]
    omega
  exact M0.Runtime.Reloc.Family.Queries.SkipReturn.putSelf area.s2

private theorem Area.spillKeeps (area : Area d sp cur abi) (high : offset (frame sp+56)+8 ≤ offset a)
    (slot : Slot cs a v) : Slot (spill cs sp abi) a v := by
  obtain ⟨_,p,q,r,u⟩ := area.slots
  unfold spill
  refine Slot.put (Slot.put (Slot.put (Slot.put slot _ ?_) _ ?_) _ ?_) _ ?_
  all_goals simp only [Cell.disjoint,Bool.or_eq_true,decide_eq_true_eq]; omega

theorem Area.streamLive (area : Area d sp cur abi) (pos : Position cs cur j len) :
    Position (spill cs sp abi) cur j len := by
  have := area.before
  have := area.stream
  exact ⟨area.spillKeeps area.before pos.ptr,area.spillKeeps (by omega) pos.left⟩

theorem Area.linkLive (area : Area d sp cur abi) :
    Slot (pushed cs sp) (str sp+24) (.lit commit) :=
  M0.Runtime.Reloc.Family.Queries.SkipReturn.putSelf area.link

private theorem toStringFrame (high : offset (str sp+24)+8 ≤ offset a)
    (old : Slot cs a v) : Slot (pushed cs sp) a v := by
  apply Slot.put old
  simp only [Cell.disjoint,Bool.or_eq_true,decide_eq_true_eq]
  exact Or.inl high

def Values (xs : Cells) (abi : ABI) (dt : File) (j len : Nat) :=
  (Cell.mk (offset (abi.out+24)) 8 (.lit (addr (size dt j)))).put
    ((Cell.mk (offset (abi.out+16)) 8 (.ptr (addr (j+12)))).put
      ((Cell.mk (offset (abi.out+8)) 8 (.lit (addr len))).put
        ((Cell.mk (offset (abi.out+0)) 8 (.ptr (addr (start dt j)))).put xs)))

theorem Area.fields (area : Area d sp cur abi) :
    Fields (Values ys abi dt j len) abi dt j len := by
  obtain ⟨p,q,r,_⟩ := area.order
  unfold Values
  constructor
  · refine Slot.put (Slot.put (Slot.put
      (M0.Runtime.Reloc.Family.Queries.SkipReturn.putSelf area.name) _ ?_) _ ?_) _ ?_
    all_goals simp only [Cell.disjoint,Bool.or_eq_true,decide_eq_true_eq]; omega
  · refine Slot.put (Slot.put (M0.Runtime.Reloc.Family.Queries.SkipReturn.putSelf area.width) _ ?_) _ ?_
    all_goals simp only [Cell.disjoint,Bool.or_eq_true,decide_eq_true_eq]; omega
  · refine Slot.put (M0.Runtime.Reloc.Family.Queries.SkipReturn.putSelf area.value) _ ?_
    simp only [Cell.disjoint,Bool.or_eq_true,decide_eq_true_eq]
    omega
  exact M0.Runtime.Reloc.Family.Queries.SkipReturn.putSelf area.len

def After (xs ys : Cells) (sp : PAddr) :=
  ∀ a v, offset (str sp+24) ≤ offset a → Slot xs a v → Slot ys a v

private theorem Area.across (area : Area d sp cur abi)
    (keep : After (pushed (advanced xs sp cur abi stop limit) sp) ys sp)
    (high : offset (str sp+24)+8 ≤ offset a) (old : Slot (advanced xs sp cur abi stop limit) a v)
    (out : offset a+8 ≤ offset (abi.out+0) ∨ offset (abi.out+24)+8 ≤ offset a) :
    Slot (Values ys abi dt j len) a v := by
  obtain ⟨b,c,e,f⟩ := area.order
  have ok := keep a v (by omega) (toStringFrame high old)
  unfold Values
  refine Slot.put (Slot.put (Slot.put (Slot.put ok _ ?_) _ ?_) _ ?_) _ ?_
  all_goals simp only [Cell.disjoint,Bool.or_eq_true,decide_eq_true_eq]; omega

private theorem Area.frameSlot (area : Area d sp cur abi)
    (keep : After (pushed (advanced xs sp cur abi stop limit) sp) ys sp)
    (high : offset (str sp+24)+8 ≤ offset a) (low : offset a+8 ≤ offset (frame sp+56)+8)
    (old : Slot (spill xs sp abi) a v) :
    Slot (Values ys abi dt j len) a v := by
  have := area.before
  have := area.stream
  have := area.slots.2.2.2.2
  apply area.across keep high _ (.inl (by omega))
  unfold advanced saved
  refine Slot.put (Slot.put old _ ?_) _ ?_
  all_goals simp only [Cell.disjoint,Bool.or_eq_true,decide_eq_true_eq]; omega

theorem Area.restore (area : Area d sp cur abi)
    (keep : After (pushed (advanced xs sp cur abi stop limit) sp) ys sp) :
    Restore (Values ys abi dt j len) sp abi := by
  obtain ⟨a,b,c,e,f⟩ := area.slots
  obtain ⟨ra,s0,s1,s2⟩ := area.slotsLive (cs := xs)
  exact ⟨area.frameSlot keep (by omega) (by omega) ra,
    area.frameSlot keep (by omega) (by omega) s0,area.frameSlot keep (by omega) (by omega) s1,
    area.frameSlot keep (by omega) (by omega) s2⟩

theorem Area.output (area : Area d sp cur abi)
    (keep : After (pushed (advanced xs sp cur abi stop limit) sp) ys sp) :
    Position (Values ys abi dt j len) cur stop (limit-stop) ∧
      Safe xs (Values ys abi dt j len) sp cur abi := by
  obtain ⟨a,b,c,e,f⟩ := area.slots
  obtain ⟨u,v,x,y⟩ := area.order
  have := area.before
  have := area.stream
  have := area.apart
  constructor
  · constructor
    · apply area.across keep (by omega) _ (by omega)
      unfold advanced saved
      refine Slot.put (M0.Runtime.Reloc.Family.Queries.SkipReturn.putSelf area.base.pointer) _ ?_
      simp only [Cell.disjoint,Bool.or_eq_true,decide_eq_true_eq]
      omega
    exact area.across keep (by omega)
      (M0.Runtime.Reloc.Family.Queries.SkipReturn.putSelf area.base.length) (by omega)
  intro p z high clear old
  apply area.across keep (by omega) _ (.inr (by omega))
  unfold advanced saved
  exact Slot.put (Slot.put (area.spillKeeps (by omega) old)
    ⟨offset (cur+0),8,.ptr (addr stop)⟩ clear.2.1)
    ⟨offset (cur+8),8,.lit (addr (limit-stop))⟩ clear.2.2

end M0.Runtime.Reloc.Family.Queries.SkipProperty
