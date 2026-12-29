import M0.Runtime.Metadata.Execute
import M0.Runtime.Allocation.Source

/-! The metadata footprint lies within the linked image. In particular
all allocated pointers and AP pages survive the scans and logging call,
even on a bank with a non-reference size. -/
namespace M0.Runtime.Metadata
open MachCSL LeanRV64D M0.Early M0.Regions.Normalize M0.Rust.PostFdt Report

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

variable {b : BootConfig} {m t : Memory} {s : State}

theorem above {a : PAddr} {n : Nat} (h : Geometry.imageEnd ≤ a.toNat) : untouched a n := by
  intro p hp
  exact Or.inl (Nat.le_trans (insideImage p hp).2 h)

theorem afterTable {a : PAddr} {n : Nat} (h : (layoutFor b).kernelEnd ≤ a.toNat) :
    untouched a n := above h

theorem copySafe (p : Allocation.Plan b) (i : Fin (b.harts-1))
    {off : PAddr} (ho : off.toNat < 4096) {n : Nat} :
    untouched (Allocation.dst b i + off) n := by
  apply afterTable (b := b)
  have hi := i.isLt
  obtain ⟨start,_,_,_⟩ := p.copyBound (Nat.le_of_lt hi)
  have limit := (p.copyBound (j := i.val+1) hi).2.2.2
  rw [Allocation.step] at limit
  rw [BitVec.toNat_add, p.dst_eq (Nat.le_of_lt hi), Nat.mod_eq_of_lt (by omega)]
  unfold copiesStart at start
  omega

theorem Retains.copies (h : Retains m t) (p : Allocation.Plan b)
    (copies : Report.Copies b m) : Report.Copies b t := by
  obtain ⟨storage,len,flag,ap⟩ := copies
  refine ⟨h storage (by decide +kernel),h len (by decide +kernel),h flag (by decide +kernel),?_⟩
  intro i
  obtain ⟨ptr,offset,level,id⟩ := ap i
  have safe : untouched (Allocation.slot b i) 8 := by
    apply afterTable (b := b)
    rw [p.slot_eq (Nat.le_of_lt i.isLt),p.base]
    omega
  exact ⟨h ptr safe,h offset (copySafe p i (off := BitVec.ofNat 64 (8 * Allocation.apHartWord)) (by decide +kernel)),
    h level (copySafe p i (off := BitVec.ofNat 64 (8 * Allocation.flushWord)) (by decide +kernel)),
    h id (copySafe p i (off := KA.currentCpu - KA.cpuLocal) (by decide +kernel))⟩

theorem Retains.allocator (h : Retains m t) (v : Report.Allocator b m) :
    Report.Allocator b t := by
  obtain ⟨a,c,d,e,f,g,j,k⟩ := v
  refine ⟨h a ?_,h c ?_,h d ?_,h e ?_,h f ?_,h g ?_,h j ?_,h k ?_⟩
  all_goals decide +kernel

theorem End.report (e : End b s) (p : Allocation.Plan b) (h : Retains m s.mem)
    (id : Word m Allocation.current 4 0) (num : Word m Allocation.num 4 (Allocation.harts b))
    (fixed : Allocation.Fixed b m) (alloc : Report.Allocator b m) (copies : Report.Copies b m) :
    Report b s := by
  refine ⟨⟨p.valid.hartsPos,p.count⟩,p.capacity,p.layout,e.args,e.stack,
    ⟨h id ?_,h num ?_,h fixed.base ?_,h fixed.len ?_,h fixed.tree ?_,e.early,
      h fixed.isa ?_,h fixed.log ?_,e.serial⟩,e.regions,Retains.allocator h alloc,Retains.copies h p copies⟩
  all_goals decide +kernel

theorem Retains.hart {id : BitVec 32} (h : Retains m t) (old : Word m Rust.hartPA 4 id) :
    Word t Rust.hartPA 4 id := h old (by decide +kernel)

end M0.Runtime.Metadata
