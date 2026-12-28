import M0.Runtime.Geometry.Selection.Release
import M0.Runtime.Allocation.Space
import M0.Runtime.Metadata.Table

/-! Read the seven published fields from either an enclosing boot image
or the smaller memory owned by the allocator contract. -/
namespace M0.Runtime.Geometry.Selection
open MachCSL M0.Bare M0.Mapped M0.Early M0.Runtime.View M0.Runtime.Report

set_option maxHeartbeats 2200000
set_option maxRecDepth 32768

theorem payload {m : Memory} {d : Bytes} (b : Pools.Arena) {f : Allocation.CallFrame}
    (hsep : View.separated m) (stack : Allocation.Has m f.slot 8)
    (hf : Word m alloc 4 0) (has : hasSpan m ⟨alloc + 8,56,d⟩)
    (ok : descriptorFor ⟨b.lowBase,b.lowLimit,b.highBase,b.highLimit⟩ d = true) :
    Allocation.Fields b m b.lowBase 0 b.highBase f := by
  have readField {a : Addr} {v : Addr} (off : Nat)
      (hit : (Span.mk (alloc+8) 56 (fun _ => 0)).covers a 8 = true)
      (pos : (Span.mk (alloc+8) 56 (fun _ => 0)).offset a = off)
      (value : Early.read d off 8 = v) : Word m a 8 v := by
    rw [View.field hsep has hit]
    change Early.read d _ 8 = v
    exact (congrArg (fun j => Early.read d j 8) pos).trans value
  obtain ⟨h0,h8,h16,h24,h32,h40,h48⟩ := fields d ok
  exact ⟨stack,
    Allocation.wholeWord hsep ⟨_,hf⟩,hf,
    readField 0 (by decide +kernel) (by decide +kernel) h0,
    readField 8 (by decide +kernel) (by decide +kernel) h8,
    readField 16 (by decide +kernel) (by decide +kernel) h16,
    readField 24 (by decide +kernel) (by decide +kernel) h24,
    readField 32 (by decide +kernel) (by decide +kernel) h32,
    readField 40 (by decide +kernel) (by decide +kernel) h40,
    readField 48 (by decide +kernel) (by decide +kernel) h48⟩

/-- The allocator stack frame includes the AP caller's spill slot. -/
theorem payloadAtReturn {s : Early.State} {vs : Bytes} (b : Pools.Arena)
    (insp : inspectFor ⟨b.lowBase,b.lowLimit,b.highBase,b.highLimit⟩ s =
      some (Allocator.tableMem vs)) :
    Allocation.Fields b s.mem b.lowBase := by
  obtain ⟨r,m⟩ := s
  match m with
  | ⟨a,n,ys⟩ :: ⟨f,k,lock⟩ :: ⟨q,j,data⟩ :: rest =>
    simp only [inspectFor] at insp
    split at insp
    case isFalse => contradiction
    rename_i ok
    simp only [Bool.and_eq_true,checkWord_eq,beq_iff_eq,List.all_eq_true,List.mem_range] at ok
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨_,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,zero⟩,selected⟩ := ok
    obtain rfl := Option.some.inj insp
    let small (a l d v : Bytes) : Memory :=
      ⟨phys Allocator.sp,0xa0,a⟩ :: ⟨Allocator.lockPA,4,l⟩ ::
      ⟨Allocator.lockPA + 8,56,d⟩ :: Allocator.tableMem v
    change Allocation.Fields b (small ys lock data vs) b.lowBase
    refine payload b ?_ ?_ ?_ ?_ selected
    · let z : Bytes := fun _ => 0
      exact (show View.separated (small z z z z) by unfold z small; decide +kernel)
    · apply Exists.intro ((Span.mk (phys Allocator.sp) 0xa0 ys).read Allocation.apFrame.slot 8)
      exact (Allocation.head_word (by
        change (Span.mk (phys Allocator.sp) 0xa0 (fun _ => 0)).covers Allocation.apFrame.slot 8 = true
        decide +kernel)).mpr rfl
    · apply (Allocation.cons_word (by
        change (Span.mk (phys Allocator.sp) 0xa0 (fun _ => 0)).covers alloc 4 ≠ true
        decide +kernel)).mpr
      apply (Allocation.head_word (by
        change (Span.mk alloc 4 (fun _ => 0)).covers alloc 4 = true
        decide +kernel)).mpr
      unfold Span.read Span.offset
      rw [show Allocator.lockPA = alloc by rfl,Nat.sub_self]
      exact Allocation.read_word _ _ _ _ (fun i hi => by rw [Nat.zero_add]; exact zero _ hi)
    · refine ⟨⟨alloc+8,56,data⟩,by simp [small,alloc,Allocator.lockPA],?_,?_⟩
      · exact ⟨Nat.le_refl _,Nat.le_refl _⟩
      intro j _
      rw [Nat.sub_self,Nat.zero_add]
  | [] | [_] | [_,_] => contradiction

end M0.Runtime.Geometry.Selection
