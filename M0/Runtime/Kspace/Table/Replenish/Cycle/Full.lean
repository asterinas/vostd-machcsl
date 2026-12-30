import M0.Runtime.Kspace.Table.Replenish.Cycle.Installed

/-! A non-final batch always consumes one freshly returned page and
seven cache hits. The next empty-cache request is the common induction
point for successful construction and the first uncovered refill. -/
namespace M0.Runtime.Kspace.Table.Replenish.Cycle
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Pool.Transfer.Pools (View)
open Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 3200000

variable {img : Image} {b : BootConfig} {s : State} {root : PAddr} {d i : Nat}
    {x : BitVec 32} {l : BitVec 8} {n : BitVec 16} {regs : RegMap}
    {inv : Cached.Inventory} {y : View} {history : Refill.History} {f : Bytes}
    {rows : Switch.Code}


theorem shared (h : Cached.Exhausted img b regs s root d i x l n f inv y history) :
    y.g.source = y.l.source := by
  obtain ⟨_,_,reserve,_⟩ := h.trace
  exact reserve.stored.shared

theorem less (small : n.toNat ≤ i) (hi : i+8 < 512) :
    (n+8).toNat ≤ i+8 := by
  rw [BitVec.toNat_add]
  change (n.toNat + 8) % 2^16 ≤ _
  omega


variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cfg : MConf} {rsw : Nat → BitVec 2} {real : BootImage}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (image : imageBank.Within machine.ram)
    (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem full (elf : Next.ImageOK img) (cb : Step (GF := GF) img b cpu cfg rsw real rows)
    (ex : Cached.Exhausted img b regs s root d i x l n f inv y history)
    (deep : 432 ≤ d) (inner : l ≠ 1) (small : n.toNat ≤ i) (more : i+8 < 512)
    (valid : Admissible b d y) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Next.allocator
      iprop((s.own cpu ∗ block root 4096 f) ∗ Cached.assets real inv)
      (rows ++ Cached.resumeRows) Next.allocator
      iprop(∃ t : State, ⌜Cached.Exhausted img b regs t root d (i+8) x l (n+8)
          (Cached.filled f i (selected y)) (drained inv y) (after y) (history.take (selected y) 3) ∧
          Cached.Refilled b root inv.pool (selected y) inv.count (after y)⌝ ∗
        (t.own cpu ∗ block root 4096 (Cached.filled f i (selected y))) ∗
        Cached.assets real (drained inv y)) := by
  have start := cb ex deep inner small (by omega) valid
  refine Binary.path.bind (post := fun t => Issued img b regs t root d i x l n inv y history)
    (own := fun t => iprop((t.own cpu ∗ block root 4096 (Loop.insert f i (selected y))) ∗
      Cached.assets real (Cached.received inv.pool (selected y) inv.count inv.used))) start ?_
  intro v issued
  obtain ⟨u,m,iter,back,reserve,pages,ro,effect,batch,archive,cell⟩ := issued
  have path := Cached.resume (rsw := rsw) cpu hc image p cov ram elf (by omega)
    iter back reserve pages ro effect batch inner small more ex.clear real inv.used archive cell
  apply path.consequence .rfl
  unfold drained
  iintro ⟨%t,%done,H⟩
  iexists t
  iframe H
  ipureintro
  exact ⟨done,batch⟩

end M0.Runtime.Kspace.Table.Replenish.Cycle
