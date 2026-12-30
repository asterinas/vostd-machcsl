import M0.Certificates.Family.Queries.SkipReturn.Forest

/-! Derive recursive frame conditions from a single contiguous writable
stack interval. Depth counts live descendants, not sibling iterations. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipEnter
open MachCSL M0.Early M0.Bare M0.Mapped
open SkipTail (Writable addr)
open SkipReturn (Clear Layer Space lower)

set_option maxHeartbeats 4200000
set_option maxRecDepth 65536

variable [Stack.Window] {d : Data} {top point depth k : Nat} {sp cur : PAddr}

/-- Offsets are measured from the base of the selected stack window.
Every nested call consumes 80 bytes. The UTF-8 validator uses another
96 bytes temporarily at the deepest active call. -/
structure Bounds (d : Data) (top point depth : Nat) : Prop where
  align : top % 8 = 0
  aligned : point % 8 = 0
  room : 80*depth+96 ≤ top
  high : top+48 ≤ Stack.size
  below : top ≤ point
  fits : point+16 ≤ Stack.size
  writable : ∀ i, top-(80*depth+96) ≤ i → i < top → d.writable i = true

theorem Bounds.down (h : Bounds d top point (depth+1)) : Bounds d (top-80) point depth := by
  obtain ⟨al,b,l,r,q,f,w⟩ := h
  refine ⟨by omega,b,by omega,by omega,by omega,f,?_⟩
  intro i lo hi
  exact w i (by omega) (by omega)

theorem address (top k : Nat) (al : (top+k)%8 = 0) (hi : top+k+8 ≤ Stack.size) :
    offset (Stack.addr top + addr k) = top+k := by
  unfold addr
  rw [Stack.plus]
  exact (Stack.slot (top+k) al hi).index

theorem writable (top k : Nat) (al : (top+k)%8 = 0) (hi : top+k+8 ≤ Stack.size)
    (ok : ∀ i, top+k ≤ i → i < top+k+8 → d.writable i = true) :
    Writable d (Stack.addr top + addr k) 8 := by
  rw [Writable,address top k al hi]
  unfold addr
  rw [Stack.plus]
  have slot := Stack.slot (top+k) al hi
  refine ⟨slot.valid,slot.covered,List.all_eq_true.mpr ?_⟩
  intro i mem
  have bound := List.mem_range.mp mem
  exact ok _ (by omega) (by omega)

theorem narrow (h : Writable d sp 8) : Writable d sp 4 := by
  obtain ⟨allowed,covered,write⟩ := h
  constructor
  · simp only [legal,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,RamBank.contains] at allowed ⊢
    exact ⟨⟨⟨allowed.1.1.1,by omega⟩,by omega⟩,allowed.2.1,by omega⟩
  constructor
  · simp only [inStack,Span.covers,Bool.and_eq_true,decide_eq_true_eq] at covered ⊢
    exact ⟨covered.1,by omega⟩
  apply List.all_eq_true.mpr
  intro i hi
  exact List.all_eq_true.mp write i (List.mem_range.mpr (Nat.lt_trans (List.mem_range.mp hi) (by decide)))

/-- Address facts shared by the prologue, return and validator. -/
structure Offsets (sp : PAddr) (n : Nat) : Prop where
  tag : offset (sp+8) = n+8
  ptr : offset (sp+16) = n+16
  size : offset (sp+24) = n+24
  s3 : offset (sp+40) = n+40
  s2 : offset (sp+48) = n+48
  s1 : offset (sp+56) = n+56
  s0 : offset (sp+64) = n+64
  ra : offset (sp+72) = n+72

theorem offsets (al : top%8 = 0) (hi : top+80 ≤ Stack.size) :
    Offsets (Stack.addr top) top := by
  constructor
  · exact address top 8 (by omega) (by omega)
  · exact address top 16 (by omega) (by omega)
  · exact address top 24 (by omega) (by omega)
  · exact address top 40 (by omega) (by omega)
  · exact address top 48 (by omega) (by omega)
  · exact address top 56 (by omega) (by omega)
  · exact address top 64 (by omega) (by omega)
  · exact address top 72 (by omega) (by omega)

theorem Offsets.order (o : Offsets sp top) : Order sp := by
  rcases o with ⟨_,_,_,a,b,c,e,f⟩
  exact ⟨by omega,by omega,by omega,by omega⟩

theorem Offsets.layout (o : Offsets sp top) (al : point%8 = 0) (fits : point+16 ≤ Stack.size)
    (low : top+80 ≤ point) : SkipReturn.Layout sp (Stack.addr point) := by
  have ptr : offset (Stack.addr point+0) = point+0 := address point 0 al (by omega)
  have len : offset (Stack.addr point+8) = point+8 := address point 8 (by omega) fits
  rcases o with ⟨tag,_,_,a,b,c,e,f⟩
  constructor
  all_goals simp only [Clear,Cell.disjoint,Bool.or_eq_true,decide_eq_true_eq,tag,a,b,c,e,f,ptr,len]
  all_goals omega

end M0.Runtime.Reloc.Family.Queries.SkipEnter
