import M0.DeviceTree.Node.Input
import M0.Runtime.TailMemoryBase

/-! A stack span inside the 64 KiB boot stack. Both the lower stack
used by memory enumeration and the upper span used by the FDT routines
use the same instruction rules. -/
namespace M0.Runtime.Stack
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped

class Window where
  depth : Nat
  size : Nat
  bound : size ≤ depth
  low : depth ≤ 0x10000
  aligned : depth % 8 = 0

instance Window.initial : Window := ⟨0x4000,initStackSize,by decide,by decide,by decide⟩
@[instance_reducible] def Window.deep : Window := ⟨0x10000,Input.Tail.deepSize,by decide +kernel,by decide,by decide⟩

variable [w : Window]
abbrev size [v : Window] := v.size
abbrev base [v : Window] := KA.stackTop - BitVec.ofNat 64 v.depth

def addr (sp : Nat) := KA.sp - BitVec.ofNat 64 w.depth + BitVec.ofNat 64 sp

def localBank [v : Window] : RamBank :=
  ⟨(@base v).toNat,initRoPA.toNat + initRoSize - (@base v).toNat⟩

abbrev frame (r : RegMap) (st : Bytes) (m : Memory) : Early.State :=
  ⟨r,⟨base,size,st⟩ :: m⟩

structure Context where
  bank : RamBank
  blob : Span
  rest : Memory
  contains : localBank.Within bank
  above : localBank.limit ≤ blob.base.toNat

theorem Context.legal (c : Context) {va : PAddr} {n : Nat}
    (h : Early.legal va n localBank = true) : Early.legal va n c.bank = true := by
  simp only [Early.legal, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  exact ⟨h.1,c.contains.contains h.2⟩

theorem bounds :
    0xffffffff80200000 ≤ (@addr w 0).toNat ∧
    (@addr w 0).toNat + size ≤ 0xffffffff80400000 ∧
    (@addr w 0).toNat = 0xffffffff00000000 + base.toNat ∧
    base.toNat % 8 = 0 ∧ localBank.base = base.toNat ∧
    base.toNat + size ≤ localBank.limit ∧ localBank.limit = initRoPA.toNat + initRoSize := by
  have depth := w.low
  have span := w.bound
  have align := w.aligned
  have fixed : KA.stackTop.toNat = 0x80245000 ∧ KA.sp.toNat = 0xffffffff80245000 ∧
      KA.stackTop.toNat ≤ initRoPA.toNat + initRoSize := by decide +kernel
  have len : (BitVec.ofNat 64 w.depth).toNat = w.depth := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have physBase : base.toNat = 0x80245000 - w.depth := by
    unfold base
    rw [BitVec.toNat_sub_of_le (by change (BitVec.ofNat 64 w.depth).toNat ≤ KA.stackTop.toNat; omega),
      len,fixed.1]
  have virtBase : (addr 0).toNat = 0xffffffff80245000 - w.depth := by
    change (KA.sp - BitVec.ofNat 64 w.depth + 0#64).toNat = _
    rw [BitVec.add_zero,BitVec.toNat_sub_of_le (by change (BitVec.ofNat 64 w.depth).toNat ≤ KA.sp.toNat; omega),
      len,fixed.2.1]
  have endp : localBank.limit = initRoPA.toNat + initRoSize := by
    change base.toNat + (initRoPA.toNat + initRoSize - base.toNat) = _
    omega
  change size ≤ w.depth at span
  exact ⟨by omega,by omega,by omega,by omega,rfl,by omega,endp⟩

structure Slot (sp : Nat) : Prop where
  valid : legal (addr sp) 8 localBank = true
  covered : (Span.mk base size (fun _ => 0)).covers (physical (addr sp)) 8 = true
  index : (Span.mk base size (fun _ => 0)).offset (physical (addr sp)) = sp

theorem plus (sp n : Nat) : addr sp + BitVec.ofNat 64 n = addr (sp+n) := by
  rw [addr,addr,BitVec.ofNat_add,BitVec.add_assoc]

theorem minus {sp n : Nat} (h : n ≤ sp) :
    addr sp + (-BitVec.ofNat 64 n) = addr (sp-n) := by
  rw [show addr sp = addr (sp-n) + BitVec.ofNat 64 n by
    rw [plus,Nat.sub_add_cancel h],BitVec.add_assoc]
  rw [← BitVec.sub_eq_add_neg,BitVec.sub_self,BitVec.add_zero]

theorem slot (sp : Nat) (al : sp % 8 = 0) (hi : sp+8 ≤ size) : Slot sp := by
  have fixed := @bounds w
  have v : (addr sp).toNat = (addr 0).toNat + sp := by
    have eq := plus 0 sp
    rw [Nat.zero_add] at eq
    rw [← eq,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show sp < 2^64 by omega),
      Nat.mod_eq_of_lt (by omega)]
  obtain ⟨lo,hi',link,aligned,first,limit,_⟩ := fixed
  have valid : 0xffffffff80200000 ≤ (addr sp).toNat := by rw [v]; exact Nat.le_trans lo (Nat.le_add_right ..)
  have pa : (physical (addr sp)).toNat = base.toNat + sp := by
    rw [physical,ite_eq_left valid,phys,BitVec.toNat_sub_of_le
      (by change 0xffffffff00000000 ≤ (addr sp).toNat; exact Nat.le_trans (by decide) valid)]
    change (addr sp).toNat - 0xffffffff00000000 = _
    rw [v,link,Nat.add_assoc,Nat.add_sub_cancel_left]
  have below : (addr sp).toNat < 0xffffffff80400000 := by
    rw [v]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_succ_le (Nat.le_trans
      (Nat.add_le_add_left (show 1 ≤ 8 from by decide) _) hi)) _) hi'
  have inside : base.toNat + sp + 8 ≤ base.toNat + size := by
    rw [Nat.add_assoc]
    exact Nat.add_le_add_left hi _
  have align : (base.toNat + sp) % 8 = 0 := by rw [Nat.add_mod,aligned,al]
  have virt : (addr sp).toNat % 8 = 0 := by
    rw [v,link,Nat.add_assoc,Nat.add_mod,align]
  constructor
  · simp only [legal,mapped,ite_eq_left valid,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,
      RamBank.contains,pa,first]
    exact ⟨⟨⟨below,virt⟩,align⟩,Nat.le_add_right ..,Nat.le_trans inside limit⟩
  · simp only [Span.covers,Bool.and_eq_true,decide_eq_true_eq,pa]
    exact ⟨Nat.le_add_right ..,inside⟩
  · rw [Span.offset,pa,Nat.add_sub_cancel_left]

end M0.Runtime.Stack

namespace M0.Runtime.Node
def Context.window (c : Context) : @M0.Runtime.Stack.Context M0.Runtime.Stack.Window.initial :=
  ⟨c.bank,c.blob,c.rest,c.contains,c.above⟩
end M0.Runtime.Node
