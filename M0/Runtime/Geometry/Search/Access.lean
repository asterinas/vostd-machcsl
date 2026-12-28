import M0.Runtime.Geometry.Search.Spec

/-! Read the normalizer's source array after checking the scratch array cannot
intercept a load. The proof covers every slot in the 12 KiB array. -/

namespace M0.Runtime.Geometry.Normalize
open MachCSL LeanRV64D M0.Bare M0.Mapped M0.Early M0.Regions
open M0.Regions.Normalize M0.Regions.Normalize.Merge M0.Runtime.Geometry.Conditions

set_option maxHeartbeats 5200000
set_option maxRecDepth 65536

namespace Search

def ptr (i : Nat) := destination + word (i * 24)

def Rows (dst : Bytes) (i : Nat) : List Region → Prop
  | [] => True
  | a :: rest => a.atOffset dst (i * 24) ∧ Rows dst (i + 1) rest

def field (va : Addr) (off w : Nat) : Prop :=
  let tmpSpan := Span.mk (phys tmp) 0x3008 (fun _ => 0)
  let srcSpan := Span.mk (phys destination) 0x3000 (fun _ => 0)
  legal va w = true ∧ tmpSpan.covers (physical va) w = false ∧
    srcSpan.covers (physical va) w = true ∧ srcSpan.offset (physical va) = off

theorem fields (i : Nat) (h : i < 512) :
    field (ptr i) (i * 24) 8 ∧
    field (ptr i + 8) (i * 24 + 8) 8 ∧
    field (ptr i + 16) (i * 24 + 16) 1 := by
  have all : ∀ j : Fin 512, field (ptr j.val) (j.val * 24) 8 ∧
      field (ptr j.val + 8) (j.val * 24 + 8) 8 ∧
      field (ptr j.val + 16) (j.val * 24 + 16) 1 := by
    unfold field
    decide +kernel
  exact all ⟨i,h⟩

theorem readTag {dst : Bytes} {i : Nat} {a : Region} (atRow : a.atOffset dst (i*24)) :
    read dst (i*24+16) 1 = a.tag := by
  rw [← atRow.2.2]
  apply BitVec.eq_of_getLsbD_eq
  intro j h
  simp [Early.read]

theorem load {i : Site} {ops : List Site} {pc : Addr} {r : RegMap} {xs dst : Bytes}
    (op : Load) (d rs : Reg) (k : BitVec 12) (va npc : Addr) {off : Nat}
    {w : BitVec (8 * op.width)}
    (hf : field va off op.width) (hw : read dst off op.width = w)
    (he : effective r rs k = va)
    (hp : pc = i.pc := by kernel_rfl) (ha : i.act = .load op d rs k := by kernel_rfl)
    (hn : i.row.npc i.pc = npc := by kernel_rfl) (hd : d ≠ 0#5 := by decide) :
    Early.run pc ⟨r,work xs dst⟩ (i :: ops) =
      Early.run npc ⟨r.set d (op.extend w),work xs dst⟩ ops := by
  obtain ⟨hl,hm,hc,ho⟩ := hf
  change (Span.mk (phys tmp) 0x3008 xs).covers (physical va) op.width = false at hm
  change (Span.mk (phys destination) 0x3000 dst).covers (physical va) op.width = true at hc
  change (Span.mk (phys destination) 0x3000 dst).offset (physical va) = off at ho
  unfold effective at he
  rw [Early.run,ite_eq_left hp,ha,hn]
  simp only [Act.run,Load.run,withWord_eq,applyWord_eq,he,bne_iff_ne,hl,
    Bool.and_true,ite_eq_left hd,work,access,hm,hc,Bool.false_eq_true,ite_true,ite_false,Span.set,Span.read,ho,hw,Option.map_some]
  rfl

theorem ptr_succ (i : Nat) : ptr i + 24 = ptr (i+1) := by
  rw [ptr,ptr,BitVec.add_assoc,Nat.add_mul,Nat.one_mul,word,word,BitVec.ofNat_add]
  rfl

theorem ptrOff_succ (i : Nat) (d : Addr) : ptr i + d + 24 = ptr (i+1) + d := by
  rw [← ptr_succ,BitVec.add_assoc,BitVec.add_comm d,BitVec.add_assoc]

theorem ptr_test (i k : Nat) (hi : i ≤ k) (hk : k ≤ 512) (off : Addr) :
    bcond .BEQ (ptr i + off) (ptr k + off) = decide (i = k) := by
  apply Bool.eq_iff_iff.mpr
  rw [bcond,beq_iff_eq,decide_eq_true_iff,ptr,ptr,BitVec.add_left_inj,
    BitVec.add_right_inj]
  constructor
  · intro h
    have e := congrArg BitVec.toNat h
    simp only [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show i * 24 < 2^64 by omega),
      Nat.mod_eq_of_lt (show k * 24 < 2^64 by omega)] at e
    omega
  · intro h; rw [h]

theorem ptr_eq (i k : Nat) (hi : i ≤ k) (hk : k ≤ 512) :
    bcond .BEQ (ptr i) (ptr k) = decide (i = k) := by
  simpa only [BitVec.add_zero] using ptr_test i k hi hk 0#64

theorem mv_word (x : Addr) : mv x = x := by
  rw [mv,applyWord_eq]; exact BitVec.zero_add x

end Search
end M0.Runtime.Geometry.Normalize
