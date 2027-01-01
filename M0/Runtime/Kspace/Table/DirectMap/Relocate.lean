import M0.Runtime.Kspace.Table.DirectMap.Spec
import M0.Runtime.WordCopy.Stack
import M0.Runtime.Kspace.Table.Cursor.New.Return.Client

/-! Cursor::new returns a value at sp+208. The caller moves its
first four words via registers and copies ten more words with memcpy.
The last word includes two byte fields and six bytes of padding. -/
namespace M0.Runtime.Kspace.Table.DirectMap
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow Iris
open Cursor.New.Return (output)
open Report (Word)
open PadIntegral (Read)

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

variable {s u v t : State} {d : Nat} {a limit tag x y z q : PAddr} {i n : Nat}

structure Relocation (c : Cursor.Copy.Call) (s u v t : State) (d : Nat) (tag x y z : PAddr) : Prop where
  args : Cursor.Copy.Ready s d tag x y z
  stage : Cursor.Copy.PostAt c s u d tag x y z
  copy : WordCopy.Post u v (Stack.addr d + 80) (Stack.addr d + 240) 10
  init : Initialized v t d tag x y z

namespace Relocation
variable {c : Cursor.Copy.Call} (h : Relocation c s u v t d tag x y z)
include h

theorem before {w : BitVec (8*n)} (src : Word s.mem q n w)
    (lo : initStackPA.toNat + (d+240) ≤ q.toNat) : Word u.mem q n w := by
  have at160 : (physical (Stack.addr d + 160)).toNat = initStackPA.toNat + (d+160) :=
    (h.args.room.slot 160).2
  exact h.stage.writes.keep src (.inl (by omega))

theorem after {w : BitVec (8*n)} (src : Word u.mem q n w)
    (lo : initStackPA.toNat + (d+240) ≤ q.toNat) : Word t.mem q n w := by
  have at48 : (physical (Stack.addr d + 48)).toNat = initStackPA.toNat + (d+48) :=
    (h.args.room.slot 48).2
  have at80 : (physical (Stack.addr d + 80)).toNat = initStackPA.toNat + (d+80) :=
    (h.args.room.slot 80).2
  have at208 : (physical (Stack.addr d + 208)).toNat = initStackPA.toNat + (d+208) :=
    (h.args.room.slot 208).2
  obtain ⟨_,header,edit⟩ := h.init.edits
  exact edit.keep (header.keep (h.copy.writes.keep src (.inl (by omega)))
    (.inl (by omega))) (.inl (by omega))

theorem suffix (i : Nat) (hi : i < 10) :
    ∃ w, Word u.mem (physical (Stack.addr d + BitVec.ofNat 64 (240 + 8 * i))) 8 w ∧
      Word t.mem (physical (Stack.addr d + BitVec.ofNat 64 (240 + 8 * i))) 8 w ∧
      Read imageBank t.mem (Stack.addr d + BitVec.ofNat 64 (80 + 8 * i)) 8 w := by
  obtain ⟨w,old,new⟩ := h.copy.copy i hi
  have dst := h.args.room.slot (80+8 * i) (by omega) (by omega)
  have src := h.args.room.slot (240+8 * i) (by omega) (by omega)
  have here : Stack.addr d + BitVec.ofNat 64 (80 + 8 * i) = wordAt (Stack.addr d + 80) i := by
    rw [BitVec.ofNat_add,← BitVec.add_assoc]; rfl
  have there : Stack.addr d + BitVec.ofNat 64 (240 + 8 * i) = wordAt (Stack.addr d + 240) i := by
    rw [BitVec.ofNat_add,← BitVec.add_assoc]; rfl
  rw [← here] at new
  rw [← there] at old
  refine ⟨w,old,h.after old (by rw [src.2]; omega),dst.1.1,?_⟩
  have at48 : (physical (Stack.addr d + 48)).toNat = initStackPA.toNat + (d+48) :=
    (h.args.room.slot 48).2
  have at208 : (physical (Stack.addr d + 208)).toNat = initStackPA.toNat + (d+208) :=
    (h.args.room.slot 208).2
  obtain ⟨_,header,edit⟩ := h.init.edits
  exact edit.keep (header.keep new (.inl (by rw [dst.2]; omega))) (.inr (by rw [dst.2]; omega))

theorem word (i : Nat) (hi : i < 13) {w : PAddr}
    (src : Read imageBank s.mem (output d + BitVec.ofNat 64 (8 * i)) 8 w) :
    Read imageBank t.mem (Stack.addr d + 48 + BitVec.ofNat 64 (8 * i)) 8 w := by
  have direct (j : Nat) : Stack.addr d + BitVec.ofNat 64 j + BitVec.ofNat 64 (8 * i) =
      Stack.addr d + BitVec.ofNat 64 (j + 8 * i) := by rw [BitVec.ofNat_add,BitVec.add_assoc]
  change Read _ _ (Stack.addr d + BitVec.ofNat 64 208 + _) _ _ at src
  change Read _ _ (Stack.addr d + BitVec.ofNat 64 48 + _) _ _
  rw [direct] at src ⊢
  by_cases small : i < 4
  · have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases cases with rfl|rfl|rfl|rfl
    · have eq : tag = w := congrArg Prod.fst (Option.some.inj (h.args.tag.2.symm.trans src.2))
      exact eq ▸ h.init.tag
    · have eq : x = w := congrArg Prod.fst (Option.some.inj (h.args.first.2.symm.trans src.2))
      exact eq ▸ h.init.first
    · have eq : y = w := congrArg Prod.fst (Option.some.inj (h.args.second.2.symm.trans src.2))
      exact eq ▸ h.init.second
    have eq : z = w := congrArg Prod.fst (Option.some.inj (h.args.third.2.symm.trans src.2))
    exact eq ▸ h.init.third
  obtain ⟨val,old,_,dest⟩ := h.suffix (i-4) (by omega)
  rw [show 208 + 8 * i = 240 + 8 * (i-4) by omega] at src
  have off := (h.args.room.slot (240 + 8 * (i-4)) (by omega) (by omega)).2
  have same := h.before src.2 (by rw [off]; omega)
  have eq : val = w := congrArg Prod.fst (Option.some.inj (old.symm.trans same))
  rw [show 48 + 8 * i = 80 + 8 * (i-4) by omega,← eq]
  exact dest

end Relocation
end M0.Runtime.Kspace.Table.DirectMap
