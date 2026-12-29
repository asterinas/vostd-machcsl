import M0.Runtime.Processors.Map
import M0.Runtime.Allocation.CountNode

/-! The first iterator result need not be a CPU. Initialize the property
keys once, skip the non-CPU node, and enter the ordinary iterator loop
with count zero. The only stack write is the register-property key. -/
variable {allowHigh : Bool}

namespace M0.Runtime.Allocation.Processors.CpuMap
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Report
open M0.Runtime.Node.Cpus

set_option maxHeartbeats 2400000
set_option maxRecDepth 32768

variable {b : BootConfig} {r : RegMap} {m : Memory} {st : Bytes}

instance (name : Fdt.Name) : Decidable (Skippable name) := by
  unfold Skippable
  infer_instance

/-- Entered after a non-null child was returned. This can be
discharged either by the short-name loop or the full classifier. -/
structure Bypass (b : BootConfig) (m : Memory) (a : PAddr) (n : Nat) : Prop where
  positive : a ≠ 0
  run : ∀ {r : RegMap} {i : Nat} {st : Bytes}, Live r i → r.get 20 = a → Returned st a n →
    ∃ k q, program.run b.ram nodePC (Node.frame r st m) k = some (KA.fdtChild,Node.frame q st m) ∧
      Live q i ∧ q.get 1 = backPC ∧ q.get 10 = sp+0xe0 ∧ q.get 11 = Buffer.dst

theorem later {a : PAddr} {n i : Nat} (p : Plan b allowHigh) (h : Live r i)
    (tr : Traversal b (memory st m)) (pass : Bypass b m a n) (ret : Returned st a n) :
    ∃ k q, program.run b.ram backPC (Node.frame r st m) k = some (KA.fdtChild,Node.frame q st m) ∧
      AtNext b i m q st st := by
  obtain ⟨head,live⟩ := nextChild p h (ret.node m)
  rw [loopDest,ite_eq_right (fun e => pass.positive (beq_iff_eq.mp e))] at head
  obtain ⟨_,q,run,post,link,out,it⟩ := pass.run live rfl ret
  exact ⟨_,q,first head run,post,link,out,it,tr,Iterator.Kept.refl _⟩

theorem initial {a : PAddr} {n : Nat} (p : Plan b allowHigh) (stack : r.get 2 = sp) (gp : bootGP r)
    (held : Held b (memory st m)) (pass : Bypass b m a n) (ret : Returned st a n) :
    ∃ k q s, program.run b.ram firstPC (Node.frame r st m) k = some (KA.fdtChild,Node.frame q s m) ∧
      AtNext b 0 m q s st := by
  have work : Work (memory st m) := StackHead.work ⟨st,m,rfl⟩
  obtain ⟨head,live,ptr,tr⟩ := firstChild p stack gp held work (ret.node m) pass.positive
  have eq : put regPA 8 regName (memory st m) = memory (write st 0x3d20 8 regName) m := by
    have hit : (Span.mk initStackPA initStackSize st).covers regPA 8 = true := by
      change (Span.mk initStackPA initStackSize (fun _ => 0)).covers regPA 8 = true
      decide +kernel
    rw [memory,put,ite_eq_left hit]
    simp only [Span.set,Span.offset,show regPA.toNat - initStackPA.toNat = 0x3d20 by decide +kernel,memory]
  rw [eq] at head tr
  have keep : Returned (write st 0x3d20 8 regName) a n := by
    constructor
    · rw [Node.read_other _ _ _ _ (by decide)]
      exact ret.ptr
    rw [Node.read_other _ _ _ _ (by decide)]
    exact ret.len
  obtain ⟨_,q,run,post,link,out,it⟩ := pass.run live ptr keep
  exact ⟨_,q,_,transfer head run,post,link,out,it,tr,Iterator.Kept.key st⟩

end M0.Runtime.Allocation.Processors.CpuMap
