import M0.Runtime.WordCopy.Spec
import M0.Runtime.Kspace.Table.Cursor.Copy.Spec

/-! Instantiate the arbitrary copy on two disjoint stack windows.
The offsets, stack pointer and number of words remain parameters
until the cursor caller is linked. -/
namespace M0.Runtime
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Kspace.Pool.Transfer
open Report (Word)

set_option maxRecDepth 32768
set_option maxHeartbeats 1800000

namespace WordCopy
variable {s t : State} {dst src : PAddr} {d e n : Nat} {m : Memory}

theorem stackWindow (al : d % 8 = 0) (hi : d + 8*n ≤ initStackSize) :
    Geometry.Move.Window (Stack.addr d) (8*n) ∧
      (phys (Stack.addr d)).toNat = initStackPA.toNat + d := by
  have bound : initStackSize = 0x3f28 := by decide
  have fixed : (Stack.addr 0).toNat = 0xffffffff80241000 ∧ initStackPA.toNat = 0x80241000 :=
    by decide +kernel
  have pos : (Stack.addr d).toNat = (Stack.addr 0).toNat + d := by
    have step := Stack.plus 0 d
    rw [Nat.zero_add] at step
    rw [← step,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show d < 2^64 by omega),
      Nat.mod_eq_of_lt (by omega)]
  refine ⟨⟨by omega,by omega,by omega⟩,?_⟩
  rw [phys,BitVec.toNat_sub_of_le (by change 0xffffffff00000000 ≤ (Stack.addr d).toNat; omega)]
  change (Stack.addr d).toNat - 0xffffffff00000000 = _
  omega

theorem stackCell (space : Walk.StackSpace m) (al : d % 8 = 0)
    (hi : d + 8*n ≤ initStackSize) {i : Nat} (lt : i < n) :
    Has m (wordAt (phys (Stack.addr d)) i) 8 := by
  have room := (Slots.slot (d+8 * i) (by omega) (by omega)).1
  have cast : physical (Stack.addr (d+8 * i)) = wordAt (phys (Stack.addr d)) i := by
    rw [physical,ite_eq_left (stackWindow (n := 0) (d := d+8 * i) (by omega) (by omega)).1.1,
      ← Stack.plus]
    simp only [phys,wordAt,BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rw [BitVec.add_comm (BitVec.ofNat 64 (8 * i))]
  rw [← cast]
  exact space room.2

theorem stack (space : Walk.StackSpace s.mem) (dest : s.regs.get 10 = Stack.addr d)
    (source : s.regs.get 11 = Stack.addr e) (len : s.regs.get 12 = bytes n) (long : 2 ≤ n)
    (ad : d % 8 = 0) (asrc : e % 8 = 0) (hd : d+8*n ≤ initStackSize)
    (hs : e+8*n ≤ initStackSize) (sep : d+8*n ≤ e ∨ e+8*n ≤ d) :
    Ready s (Stack.addr d) (Stack.addr e) n := by
  obtain ⟨dWindow,dAddr⟩ := stackWindow ad hd
  obtain ⟨sWindow,sAddr⟩ := stackWindow asrc hs
  refine ⟨dest,source,len,long,⟨sWindow,dWindow,Nat.lt_of_lt_of_le (by decide : 0<2) long,?_⟩,?_⟩
  · change apart (phys (Stack.addr d)) (8*n) (phys (Stack.addr e)) (8*n)
    unfold apart
    omega
  intro i hi
  exact ⟨stackCell space asrc hs hi,stackCell space ad hd hi⟩

theorem Post.stackSpace (post : Post s t dst src n) (space : Walk.StackSpace s.mem) :
    Walk.StackSpace t.mem := fun ok => post.writes.has (space ok)

end WordCopy

namespace Kspace.Table.Cursor.Copy

variable {s t : State} {d : Nat} {v w x y : PAddr}

theorem PostAt.memcpy {c : Call} (h : PostAt c s t d v w x y) (room : Room d) :
    WordCopy.Ready t (Stack.addr d + 80) (Stack.addr d + 240) 10 := by
  have := room.aligned
  have := room.upper
  have dest : Stack.addr d + 80 = Stack.addr (d+80) := Stack.plus _ _
  have src : Stack.addr d + 240 = Stack.addr (d+240) := Stack.plus _ _
  rw [dest,src]
  exact WordCopy.stack h.space (h.dest.trans dest) (h.src.trans src) h.size
    (by decide) (by omega) (by omega) (by omega) (by omega) (by omega)

theorem Post.memcpy (h : Post s t d v w x y) (room : Room d) :
    WordCopy.Ready t (Stack.addr d + 80) (Stack.addr d + 240) 10 :=
  PostAt.memcpy h room

end Kspace.Table.Cursor.Copy
end M0.Runtime
