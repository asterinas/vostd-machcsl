import M0.Runtime.Kspace.Pool.Transfer.Layout
import M0.Runtime.Kspace.Pool.Split.Spec
import M0.Runtime.Kspace.Pool.Finish.Spec
import M0.Runtime.FrameAllocator.Insertion.Stack

/-! A dynamic allocation frame has two low scratch words and thirteen
callee saves. The drop callback uses five words below that frame.
Only the index of the frame varies across recursive invocations. -/
namespace M0.Runtime.Kspace.Pool.Transfer.Global
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator

set_option maxRecDepth 65536
set_option maxHeartbeats 1900000

private theorem byte (d : Nat) (hi : d + 8 ≤ initStackSize) :
    legal (Stack.addr d) 1 imageBank = true ∧
    (Span.mk initStackPA initStackSize (fun _ => 0)).covers (physical (Stack.addr d)) 8 = true ∧
    (physical (Stack.addr d)).toNat = initStackPA.toNat + d := by
  have bounds : (Stack.addr 0).toNat + initStackSize ≤ 0xffffffff80400000 ∧
      0xffffffff80200000 ≤ (Stack.addr 0).toNat ∧
      (Stack.addr 0).toNat = 0xffffffff00000000 + initStackPA.toNat ∧
      imageBank.base ≤ initStackPA.toNat ∧
      initStackPA.toNat + initStackSize ≤ imageBank.limit := by decide +kernel
  have virt : (Stack.addr d).toNat = (Stack.addr 0).toNat + d := by
    have plus := Stack.plus 0 d
    rw [Nat.zero_add] at plus
    rw [← plus,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show d < 2^64 by omega),
      Nat.mod_eq_of_lt (by omega)]
  have lo : 0xffffffff80200000 ≤ (Stack.addr d).toNat := by omega
  have pa : (physical (Stack.addr d)).toNat = initStackPA.toNat + d := by
    rw [physical,ite_eq_left lo,Mapped.phys,BitVec.toNat_sub_of_le
      (by change 0xffffffff00000000 ≤ (Stack.addr d).toNat; omega)]
    change (Stack.addr d).toNat - 0xffffffff00000000 = _
    omega
  simp only [legal,mapped,ite_eq_left lo,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,
    RamBank.contains,Span.covers,pa,Nat.mod_one,and_true]
  omega

private theorem word (d off : Nat) (al : (d+off) % 8 = 0)
    (hi : d+off+8 ≤ initStackSize) :
    Slots.valid (Stack.addr d + BitVec.ofNat 64 off) ∧
    (physical (Stack.addr d + BitVec.ofNat 64 off)).toNat = initStackPA.toNat + (d+off) := by
  rw [Stack.plus]; exact Slots.slot _ al hi

theorem insertionLayout (d : Nat) (al : d % 8 = 0) (hi : d+192 ≤ initStackSize) :
    Insertion.Stack (Stack.addr d) := by
  have stop : initStackPA.toNat + initStackSize ≤ initRoPA.toNat := by decide +kernel
  obtain ⟨layout,first⟩ := allocationLayout d al hi
  have whole := word d 16 (by omega) (by omega)
  have tag := byte (d+16) (by omega)
  have err := byte (d+16+1) (by omega)
  have value := Slots.slot (d+16+8) (by omega) (by omega)
  rw [← Stack.plus] at tag
  rw [← Stack.plus,← Stack.plus] at err value
  have start : (physical (Insertion.dst (Stack.addr d))).toNat = initStackPA.toNat + (d+16) :=
    whole.2
  have last : (Insertion.first (Stack.addr d)).toNat = initStackPA.toNat + (d+88) := first
  refine ⟨layout,tag.1,err.1,value.1.1,whole.1.1,?_,?_,?_,by omega,by omega,by omega⟩
  · simp only [List.all_cons,List.all_nil,Bool.and_eq_true]
    exact ⟨tag.2.1,err.2.1,value.1.2,True.intro⟩
  · exact err.2.2.trans (by omega)
  exact value.2.trans (by omega)

theorem splitLayout (d : Nat) (al : d % 8 = 0) (hi : d+192 ≤ initStackSize) :
    Split.Layout (Stack.addr d) ∧
      (Split.spill (Stack.addr d)).toNat = initStackPA.toNat + (d+8) := by
  have stack := insertionLayout d al hi
  have stop : initStackPA.toNat + initStackSize ≤ initRoPA.toNat := by decide +kernel
  have save := word d 8 (by omega) (by omega)
  have tag := word d 16 (by omega) (by omega)
  refine ⟨⟨save.1.1,stack.tag,stack.err,stack.value,?_,?_,stack.second,stack.last,?_⟩,save.2⟩
  · exact Bool.and_eq_true_iff.mpr ⟨save.1.2,stack.covered⟩
  · exact tag.2.trans ((Nat.add_assoc _ (d+8) 8).symm.trans
      (congrArg (· + 8) save.2.symm))
  exact Nat.le_trans (Nat.le_of_eq (congrArg (· + 24) save.2)) (by omega)

theorem dropLayout (d : Nat) (al : d % 8 = 0) (hi : d ≤ initStackSize) (lo : 48 ≤ d) :
    Finish.Drop.Layout (Stack.addr d) ∧
      (Finish.Drop.base (Stack.addr d)).toNat + 40 = initStackPA.toNat + d := by
  have stack := Slots.area (d-48) 8 40 [(1,40),(8,32),(9,24),(0,8),(0,16)] (by omega)
    (by omega) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have pos : Finish.Drop.frame (Stack.addr d) = Stack.addr (d-48) := Stack.minus lo
  have start : (Finish.Drop.base (Stack.addr d)).toNat = initStackPA.toNat + (d-48+8) := by
    rw [Finish.Drop.base,pos]
    exact stack.start
  have stop : initStackPA.toNat + initStackSize ≤ initRoPA.toNat := by decide +kernel
  refine ⟨⟨?_,?_,?_,by omega⟩,by omega⟩
  · rw [Finish.Drop.places,pos]; exact stack.ready
  · rw [Finish.Drop.places,Finish.Drop.base,pos]; exact stack.bounds
  rw [Finish.Drop.places,pos]; exact stack.apart

/-- Push and split touch only the actual allocator stack. This also
covers values above the stack but below the read-only section. -/
theorem beforeShared {d : Nat} (al : d % 8 = 0) (lo : 48 ≤ d)
    (hi : d + 192 ≤ initStackSize) {q : PAddr} {len : Nat}
    (start : initStackPA.toNat + initStackSize ≤ q.toNat) :
    apart (Finish.Drop.base (Stack.addr d)) 40 q len ∧
      apart (Split.spill (Stack.addr d)) 24 q len := by
  have push := (dropLayout d al (by omega) lo).2
  have spill := (splitLayout d al hi).2
  exact ⟨.inl (by omega),.inl (by omega)⟩

end M0.Runtime.Kspace.Pool.Transfer.Global
