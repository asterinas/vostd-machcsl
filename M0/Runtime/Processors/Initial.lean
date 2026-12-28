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
  {pa : PAddr} {dt : File} {pos left : Nat} {name : Fdt.Name}

instance (name : Fdt.Name) : Decidable (Skippable name) := by
  unfold Skippable
  infer_instance

theorem initial (p : Plan b allowHigh) (stack : r.get 2 = sp) (gp : bootGP r)
    (held : Held b (memory st m)) (reader : Node.Property.Reader b.ram m pa dt)
    (parsed : Fdt.cstr dt pos left = some name) (short : Skippable name)
    (ret : Returned st (Node.Name.location pa pos) name.length) :
    ∃ k q s, program.run b.ram firstPC (Node.frame r st m) k = some (KA.fdtChild,Node.frame q s m) ∧
      AtNext b 0 m q s st := by
  have work : Work (memory st m) := StackHead.work ⟨st,m,rfl⟩
  have tag := returnedTag reader parsed short ret
  obtain ⟨head,live,ptr,tr⟩ := firstChild p stack gp held work (ret.node m) (tag.plain.nonzero tag.lo)
  have eq : put regPA 8 regName (memory st m) = memory (write st 0x3d20 8 regName) m := by
    have hit : (Span.mk initStackPA initStackSize st).covers regPA 8 = true := by
      change (Span.mk initStackPA initStackSize (fun _ => 0)).covers regPA 8 = true
      decide +kernel
    rw [memory,put,ite_eq_left hit]
    simp only [Span.set,Span.offset,show regPA.toNat - initStackPA.toNat = 0x3d20 by decide +kernel,memory]
  rw [eq] at head tr
  have keep : Returned (write st 0x3d20 8 regName) (Node.Name.location pa pos) name.length := by
    constructor
    · rw [Node.read_other _ _ _ _ (by decide)]
      exact ret.ptr
    rw [Node.read_other _ _ _ _ (by decide)]
    exact ret.len
  obtain ⟨q,run,post⟩ := fromNode p live ptr (returnedTag reader parsed short keep)
  exact ⟨_,q,_,transfer head run,post.live,post.link,post.out,post.it,tr,Iterator.Kept.key st⟩

end M0.Runtime.Allocation.Processors.CpuMap
