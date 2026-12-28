import M0.Runtime.Allocation.Lookup

/-! The result slots for device_type and reg do not overlap the key
pointer or saved registers. The two queries inside is_usable_hart end
immediately before the saved counter. -/

namespace M0.Runtime.Allocation.Processors.Lookup
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay
open M0.Runtime.Stack
open M0.Runtime.Node (one sites)
open M0.Runtime.Node.Property

set_option maxHeartbeats 3400000
set_option maxRecDepth 32768

open M0.Runtime.Node.Cpus M0.Runtime.Report

variable {r : RegMap} {st : Bytes} {m : Memory} {off out j : Nat} {pa q n ret : PAddr} {dt : File}

variable {b : BootConfig} {s : Bytes} {i : Nat} {u : RegMap}

theorem localLayout : Layout 0x3c30 0x3cf0 := by
  constructor <;> decide +kernel

theorem deviceLayout : Layout 0x3c60 0x3ea8 := by
  constructor <;> decide +kernel

theorem regLayout : Layout 0x3c60 0x3ec8 := by
  constructor <;> decide +kernel

theorem preserved (h : Usable.Saved b r st m i) (post : Node.Property.Returned r u)
    (keep : Outside st s 0x3c30 0x3cf0) : Usable.Saved b u s m i :=
  h.keep (post.sp.trans h.stack) post.gp (Returned.savedAll post)
    (fun j hj => keep j (by omega) (by omega))

theorem traversal (h : Traversal b (memory st m)) (keep : Outside st s 0x3c60 out)
    (lo : 0x3d28 ≤ out) (hi : out+32 ≤ 0x3ee8) : Traversal b (memory s m) := by
  have shape : (memory s m).map View.area = (memory st m).map View.area := rfl
  refine ⟨h.toHeld.keep shape ?_,h.work.transport shape,?_⟩
  · intro a n v w ha
    have bound : initStackPA.toNat + 0x3ee8 ≤ Processors.base.toNat := by decide +kernel
    let src := Span.mk initStackPA initStackSize st
    let dst := Span.mk initStackPA initStackSize s
    by_cases hit : src.covers a n = true
    · rw [memory,head_word (s := dst) hit]
      have eq := (head_word (s := src) hit).mp w
      refine Eq.trans ?_ eq
      apply Allocation.read_ext
      intro j _
      change s (a.toNat - initStackPA.toNat + j) = st _
      exact keep _ (by omega) (by omega)
    rw [memory,cons_word (s := dst) hit]
    exact (cons_word (s := src) hit).mp w
  let src := Span.mk initStackPA initStackSize st
  let dst := Span.mk initStackPA initStackSize s
  have hit : src.covers regPA 8 = true := by
    change (Span.mk initStackPA initStackSize (fun _ => 0)).covers regPA 8 = true
    decide +kernel
  rw [memory,head_word (s := dst) hit]
  have eq := (head_word (s := src) hit).mp h.reg
  refine Eq.trans ?_ eq
  simp only [src,dst,Span.read,Span.offset,show regPA.toNat - initStackPA.toNat = 0x3d20 by decide +kernel]
  exact Allocation.read_ext _ _ _ _ fun j hj => keep _ (by omega) (by omega)

theorem regData {a : PAddr} (found : Found st 0x3ec8 a 4)
    (bytes : ∀ j, j < 4 → ∃ x, Byte b (memory st m) (a+Ascii.idx j) x) :
    Cell.Data b (memory st m) a := by
  have base (j : Nat) (hj : j ≤ 24) (ok : j % 8 = 0) :
      let a := Cell.pa + Ascii.idx j
      Word (memory st m) a 8 (read st (0x3ec8+j) 8) := by
    have cases : j = 0 ∨ j = 8 ∨ j = 16 ∨ j = 24 := by omega
    have hit : (Span.mk initStackPA initStackSize (fun _ => 0)).covers (Cell.pa + Ascii.idx j) 8 = true := by
      rcases cases with rfl | rfl | rfl | rfl <;> decide +kernel
    have off : (Cell.pa + Ascii.idx j).toNat - initStackPA.toNat = 0x3ec8+j := by
      rcases cases with rfl | rfl | rfl | rfl <;> decide +kernel
    dsimp only
    rw [memory,head_word (s := Span.mk initStackPA initStackSize st) hit]
    simp only [Span.read,Span.offset,off]
  have first := bytes 0 (by decide)
  rw [show Ascii.idx 0 = 0#64 by rfl, BitVec.add_zero] at first
  have ptr := base 16 (by decide) (by decide)
  have len := base 24 (by decide) (by decide)
  rw [found.ptr] at ptr
  rw [found.size] at len
  have name := base 0 (by decide) (by decide)
  dsimp only at name
  rw [show Ascii.idx 0 = 0#64 by rfl,BitVec.add_zero] at name
  exact ⟨⟨_,name,found.name⟩,ptr,len,first,bytes 1 (by decide),bytes 2 (by decide),bytes 3 (by decide)⟩

end M0.Runtime.Allocation.Processors.Lookup
