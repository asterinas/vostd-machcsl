import M0.DeviceTree.Memory.Discovery

/-! Connect the checked node result and saved registers to the memory
decoder on the original boot memory, including the zero record count. -/

namespace M0.Runtime.Reloc
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

namespace Discover
open Geometry M0.Regions M0.Rust.PostFdt Allocation View
local instance : Stack.Window := Stack.Window.deep

variable {dt : File} {pa : PAddr} {fw : Nat} {img : Image}
    {e : Env} {v : Model} {st u : Bytes} {m : Memory}

theorem regs (h : Answer dt v) (gp : bootGP e.regs) :
    Reserved.known (v.regs.eval e) DecodeStart.initial = true ∧ bootGP (v.regs.eval e) := by
  constructor
  · apply List.all_eq_true.mpr
    rintro ⟨j,x⟩ hj
    have eq := List.all_eq_true.mp h.1 (j,x) hj
    simp only [Bool.and_eq_true,decide_eq_true_eq,checkWord_eq] at eq ⊢
    rw [Regs.eval_get,eq.2]
    exact ⟨eq.1,rfl⟩
  rw [bootGP,Regs.eval_get,h.2.1]
  exact gp

abbrev span (st : Bytes) : Span := ⟨Stack.base,Stack.size,st⟩

theorem iterator (h : Answer dt v) (mem : Match e st v.cells)
    (pos : e.base = Rust.linearVA pa) :
    DecodeStart.Iterator (Fdt.memoryWidths dt) (bytes st m)
      (Rust.linearVA pa + BitVec.ofNat 64 ((DecodeRoute.offset dt).getD 0)) := by
  obtain ⟨_,_,ptr,len,ac,sc⟩ := h
  constructor
  · rw [bytes,head_word (s := span st)
      (show (span (fun _ => 0)).covers DecodeStart.src 8 = true by decide +kernel)]
    rw [Span.read,show (span st).offset DecodeStart.src = 0x9d20 from
      (show (span (fun _ => 0)).offset DecodeStart.src = 0x9d20 by decide +kernel)]
    rw [mem.lookup ptr,trunc8,Value.eval,pos]
    rfl
  · rw [bytes,head_word (s := span st)
      (show (span (fun _ => 0)).covers (DecodeStart.src+8) 8 = true by decide +kernel)]
    rw [Span.read,show (span st).offset (DecodeStart.src+8) = 0x9d28 from
      (show (span (fun _ => 0)).offset (DecodeStart.src+8) = 0x9d28 by decide +kernel)]
    rw [mem.lookup len,trunc8]
    rfl
  · rw [bytes,head_word (s := span st)
      (show (span (fun _ => 0)).covers (DecodeStart.src+16) 8 = true by decide +kernel)]
    rw [Span.read,show (span st).offset (DecodeStart.src+16) = 0x9d30 from
      (show (span (fun _ => 0)).offset (DecodeStart.src+16) = 0x9d30 by decide +kernel)]
    rw [mem.lookup ac,trunc8]
    rfl
  rw [bytes,head_word (s := span st)
    (show (span (fun _ => 0)).covers (DecodeStart.src+24) 8 = true by decide +kernel)]
  rw [Span.read,show (span st).offset (DecodeStart.src+24) = 0x9d38 from
      (show (span (fun _ => 0)).offset (DecodeStart.src+24) = 0x9d38 by decide +kernel)]
  rw [mem.lookup sc,trunc8]
  rfl

def stable (a : PAddr) (n : Nat) : Prop :=
  (span (fun _ => 0)).covers a n = true ∧ Stack.base.toNat + 0x6d10 ≤ a.toNat ∧
    (a.toNat + n ≤ Stack.base.toNat + 0x9d20 ∨ Stack.base.toNat + 0x9e40 ≤ a.toNat)

instance (a : PAddr) (n : Nat) : Decidable (stable a n) := by unfold stable; infer_instance

theorem unchanged {t : Memory} {a : PAddr} {n : Nat} {x : BitVec (8*n)}
    (allow : Allows (data img dt) st u) (sep : View.separated t)
    (has : View.hasSpan t (span st)) (word : Report.Word t a n x)
    (safe : stable a n) : Report.Word (bytes u m) a n x := by
  rw [bytes,head_word (s := span u) safe.1]
  refine Eq.trans ?_ ((View.field sep has safe.1).mp word)
  apply read_ext
  intro j hj
  apply allow
  change (decide (a.toNat - Stack.base.toNat + j < 0x6d10) ||
    (decide (0x9d20 ≤ a.toNat - Stack.base.toNat + j) &&
    decide (a.toNat - Stack.base.toNat + j < 0x9e40))) = false
  simp only [Bool.or_eq_false_iff,decide_eq_false_iff_not,Bool.and_eq_false_imp,
    decide_eq_true_eq]
  have b := safe.2
  omega

theorem source [platform : Board] (i : Input machine dt pa fw) {s t : State}
    (old : Parser.Ready i.config m s) (has : View.hasSpan s.mem (span st))
    (base : e.base = Rust.linearVA pa) (gp : bootGP e.regs)
    (h : Answer dt v) (mem : Match e u v.cells) (allow : Allows (data img dt) st u)
    (rel : View.simulation.holds (v.state e u (tail img pa dt)) t) :
    DecodeRoute.Source i.config dt ((DecodeRoute.offset dt).getD 0) t := by
  obtain ⟨args,global⟩ := regs h gp
  have it := iterator (m := tail img pa dt) h mem base
  have blob : View.hasSpan (bytes u (tail img pa dt)) (Node.blob pa dt) :=
    ⟨_,List.mem_of_getElem? (i := 1) rfl,Subspan.refl _⟩
  have small : View.simulation.rel (bytes u (tail img pa dt)) t.mem := rel.2
  have stack := liftSpan small (show View.hasSpan (bytes u (tail img pa dt)) (span u) from
    ⟨_,List.mem_cons_self,Subspan.refl _⟩)
  have lo : View.available t.mem Buffers.deep := by
    obtain ⟨d,hd,sub⟩ := stack
    exact ⟨_,List.mem_map_of_mem hd,sub.1⟩
  refine ⟨small.2.1,lo,by rw [← rel.1]; exact args,by rw [← rel.1]; exact global,?_,?_,
    View.simulation.word small (unchanged allow old.sep has old.count (by decide +kernel))⟩
  · rw [i.address]
    exact liftSpan small blob
  rw [i.address]
  exact ⟨View.simulation.word small it.address,View.simulation.word small it.size,
    View.simulation.word small it.ac,View.simulation.word small it.sc⟩

end Discover

end M0.Runtime.Reloc
