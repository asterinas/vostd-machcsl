import M0.Runtime.Kspace.Table.Replenish.Admissible
import M0.Runtime.Kspace.Table.Cached.Resume
import M0.Runtime.Kspace.Table.Cached.Final
import M0.Runtime.Kspace.Table.DirectMap.PTE.Encode.ISA

/-! One invocation of the allocator by the root-table loop. The input is
an empty cache, an existing prefix of the parent and the current RAM.
The output already contains the new pointer and cleared child. The
child unlock and the subsequent cache hits belong to the loop. Keep
the ISA cells at the allocator return alongside the write footprint
of the child installation. Both the final and full batch use them. -/
namespace M0.Runtime.Kspace.Table.Replenish.Cycle
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Pool.Transfer.Pools (View)
open Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 2100000

def Issued (img : Image) (b : BootConfig) (regs : RegMap) (t : State) (root : PAddr)
    (d i : Nat) (x : BitVec 32) (l : BitVec 8) (n : BitVec 16) (inv : Cached.Inventory)
    (y : View) (history : Refill.History) : Prop :=
  ∃ u m, Loop.Iteration b regs u root d i x l n ∧
    AllocEntry.Returned b u t root (selected y) d n ∧
    Reserve b m root (after y) (history.take (selected y) 3) ∧
    Pages b m (Cache.Hit.batch (selected y) 7) (inv.count-4096) ∧ ReadOnly img m ∧
    AllocEntry.Success.Effect b root (selected y) d m t.mem ∧
    Cached.Refilled b root inv.pool (selected y) inv.count (after y) ∧
    Cached.Archive b root (after y) inv.used (selected y :: Cached.pending (selected y)) m ∧
    ∃ word, DirectMap.PTE.Encode.ISA m word b.harts

def Step [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (img : Image) (b : BootConfig) (cpu : CPU) (cfg : MConf) (rsw : Nat → BitVec 2)
    (real : BootImage) (rows : Switch.Code) : Prop :=
  ∀ {regs s root d i x l n f inv y history},
    Cached.Exhausted img b regs s root d i x l n f inv y history →
    432 ≤ d → l ≠ 1 → n.toNat ≤ i → i < 512 → Admissible b d y →
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Next.allocator
      iprop((s.own cpu ∗ block root 4096 f) ∗ Cached.assets real inv) rows Advance.entry
      iprop(∃ t : State, ⌜Issued img b regs t root d i x l n inv y history⌝ ∗
        (t.own cpu ∗ block root 4096 (Loop.insert f i (selected y))) ∗
        Cached.assets real (Cached.received inv.pool (selected y) inv.count inv.used))

end M0.Runtime.Kspace.Table.Replenish.Cycle
