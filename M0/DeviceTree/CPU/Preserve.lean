import M0.DeviceTree.CPU.Result
import M0.Runtime.Allocation.CountNode

/-! The iterator moves the cursor but preserves the caller's count,
keys, parent slice, allocator words and saved registers. -/

namespace M0.Runtime.Reloc
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

namespace Child
open Allocation Allocation.Processors Node.Cpus

variable {first : Bool} {s : Step} {dt : File} {pa : PAddr} {r t : RegMap}
  {st u : Bytes} {b : BootConfig} {n : Nat} {m : Memory}

theorem preserved {j : Nat} (h : 0x3d20 ≤ j ∧ j < 0x3db0 ∨
    0x3dc0 ≤ j ∧ j < 0x3e00 ∨ 0x3e38 ≤ j) :
    writable (counting first) j = false := by
  simp [writable,counting]
  omega

theorem Result.cursor (res : Result (counting first) s pa dt r t st u)
    (cur : Cursor st pa dt 0x3db0 s.parent s.pos) :
    Cursor u pa dt 0x3db0 s.parent s.stop := by
  have eq (k : Nat) (lo : 0x3dc0 ≤ k) (hi : k+8 ≤ 0x3e00) :
      read u k 8 = read st k 8 :=
    read_ext _ _ _ _ fun _ _ => res.outside _ (preserved (by omega))
  exact ⟨res.current,(res.outside _ (preserved (by decide))).trans cur.active,
    (eq _ (by decide) (by decide)).trans cur.tree,
    (eq _ (by decide) (by decide)).trans cur.outer.ptr,
    (eq _ (by decide) (by decide)).trans cur.outer.len⟩

theorem Result.held (res : Result (counting first) s pa dt r t st u)
    (h : Held b (memory st m)) : Held b (memory u m) := by
  apply h.keep (t := memory u m) rfl
  intro a n v w ha
  let src : Span := ⟨initStackPA,initStackSize,st⟩
  let dst : Span := ⟨initStackPA,initStackSize,u⟩
  by_cases hit : src.covers a n = true
  · rw [memory,head_word (s := dst) hit]
    refine Eq.trans ?_ ((head_word (s := src) hit).mp w)
    apply read_ext
    intro j _
    have lo : initStackPA.toNat + 0x3e38 ≤ Processors.base.toNat := by decide +kernel
    apply res.outside
    change writable _ (a.toNat - initStackPA.toNat + j) = false
    exact preserved (Or.inr (Or.inr (by omega)))
  rw [memory,cons_word (s := dst) hit]
  exact (cons_word (s := src) hit).mp w

theorem Result.traversal (res : Result (counting first) s pa dt r t st u)
    (h : Traversal b (memory st m)) : Traversal b (memory u m) := by
  refine ⟨res.held h.toHeld,StackHead.work ⟨u,m,rfl⟩,?_⟩
  have hit : (Span.mk initStackPA initStackSize (fun _ => 0)).covers regPA 8 = true :=
    by decide +kernel
  rw [memory,head_word (s := Span.mk initStackPA initStackSize u) hit]
  refine Eq.trans ?_ ((head_word (s := Span.mk initStackPA initStackSize st) hit).mp h.reg)
  simp only [Span.read,Span.offset,
    show regPA.toNat - initStackPA.toNat = 0x3d20 by decide +kernel]
  exact read_ext _ _ _ _ fun _ _ => res.outside _ (preserved (by omega))

theorem Result.live (res : Result (counting first) s pa dt r t st u)
    (h : Live r n) : Live t n := by
  have k := res.returned
  exact ⟨k.sp.trans h.stack,k.gp.trans h.gp,
    (congrArg (BitVec.extractLsb' 0 32) k.s0).trans h.count,
    k.s1.trans h.cpu,k.s2.trans h.type,
    (k.saved _ (by decide) (by decide)).trans h.fromPtr,
    (k.saved _ (by decide) (by decide)).trans h.toPtr,
    (k.saved _ (by decide) (by decide)).trans h.threshold,
    (k.saved _ (by decide) (by decide)).trans h.marker,
    (k.saved _ (by decide) (by decide)).trans h.three⟩

end Child

end M0.Runtime.Reloc
