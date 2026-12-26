import M0.Runtime.Allocation.LookupState

/-! The iterator occupies the 80 bytes immediately before the child return
slot. Calls to is_usable_hart and the property readers may write on both
sides of this interval. Track all its bytes, including padding and flags. -/

namespace M0.Runtime.Allocation.Processors
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Node M0.Runtime.Replay M0.Runtime.Report

set_option maxHeartbeats 3800000
set_option maxRecDepth 32768


variable {b : BootConfig} {r : RegMap} {st : Bytes} {m : Memory} {a : PAddr} {i : Nat}

variable {s t : Bytes}

namespace Iterator

def Kept (st s : Bytes) : Prop :=
  ∀ j, 0x3db0 ≤ j → j < 0x3e00 → s j = st j

theorem Kept.refl (st : Bytes) : Kept st st := fun _ _ _ => rfl

theorem Kept.trans (h : Kept st s) (g : Kept s t) : Kept st t :=
  fun j lo hi => (g j lo hi).trans (h j lo hi)

theorem Kept.word (h : Kept st s) (off n : Nat) (lo : 0x3db0 ≤ off) (hi : off+n ≤ 0x3e00) :
    read s off n = read st off n := Allocation.read_ext _ _ _ _ fun _ _ => h _ (by omega) (by omega)

theorem Kept.slice {pa : PAddr} {dt : File} {j : Nat} (h : Kept st s)
    (src : Node.Property.Slice st 0x3db0 pa dt j) : Node.Property.Slice s 0x3db0 pa dt j :=
  ⟨(h.word _ _ (by decide) (by decide)).trans src.ptr,
   (h.word _ _ (by decide) (by decide)).trans src.len⟩

theorem Kept.flag (h : Kept st s) : s 0x3df8 = st 0x3df8 := h _ (by decide) (by decide)

theorem Kept.stack {off : Nat} (h : ∀ j, off ≤ j → s j = st j)
    (lo : off ≤ 0x3db0 := by decide +kernel) : Kept st s :=
  fun j hj _ => h j (Nat.le_trans lo hj)

theorem Kept.outside {off out : Nat} (h : Lookup.Outside st s off out)
    (before : off+192 ≤ 0x3db0 := by decide +kernel)
    (away : out+32 ≤ 0x3db0 ∨ 0x3e00 ≤ out := by decide +kernel) : Kept st s :=
  fun _ _ _ => h _ (by omega) (by omega)

theorem Kept.spilled (r : RegMap) (st : Bytes) : Kept st (Usable.spilled r st) := by
  intro j lo _
  rw [Usable.spilled,write,ite_eq_right (by omega),write,ite_eq_right (by omega)]

theorem Kept.key (st : Bytes) : Kept st (write st 0x3d20 8 regName) := by
  intro j lo _
  rw [write,ite_eq_right (by omega)]

theorem Kept.pack (w : Writes (Cpus.memory st m) (Cpus.memory s m) Pack.pa 0x70) :
    Kept st s := by
  intro j _ hi
  let a := BitVec.ofNat 64 (initStackPA.toNat + j)
  have top : initStackPA.toNat + 0x3e00 ≤ Pack.pa.toNat := by decide +kernel
  have len : 0x3e00 ≤ initStackSize := by decide +kernel
  have eq : a.toNat = initStackPA.toNat + j := by
    have := Pack.pa.isLt
    unfold a
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have byte (t : Bytes) : Word (Cpus.memory t m) a 1 (t j) := by
    have hit : (Span.mk initStackPA initStackSize t).covers a 1 = true := by
      simp only [Span.covers,Bool.and_eq_true,decide_eq_true_eq,eq]
      omega
    rw [Cpus.memory,head_word hit]
    have word := nth_read t j 1 0 (by decide)
    rw [Nat.add_zero,nthByte_one] at word
    simp only [Span.read,Span.offset,eq,Nat.add_sub_cancel_left]
    exact word
  have src := w.keep (byte st) (Or.inr (by omega))
  have dst := byte s
  unfold Word at src dst
  rw [dst] at src
  exact (Prod.mk.inj (Option.some.inj src)).1

end Iterator

structure AtNext (b : BootConfig) (i : Nat) (m : Memory) (t : RegMap) (s st : Bytes) : Prop where
  live : Live t i
  ra : t.get 1 = backPC
  dst : t.get 10 = sp+0xe0
  ptr : t.get 11 = Buffer.dst
  held : Traversal b (Cpus.memory s m)
  kept : Iterator.Kept st s

theorem AtNext.prepend (post : AtNext b i m r s t) (before : Iterator.Kept st t) :
    AtNext b i m r s st :=
  { post with kept := before.trans post.kept }

end M0.Runtime.Allocation.Processors
