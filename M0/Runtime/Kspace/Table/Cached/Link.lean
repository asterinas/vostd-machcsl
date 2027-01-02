import M0.Runtime.Kspace.Table.Cached.Proof
import M0.Runtime.Kspace.Table.Cached.Batch

/-! Supply the table loop from the per-CPU cache for arbitrary available
pages, with a separate specialization for a newly acquired block. -/
namespace M0.Runtime.Kspace.Table.Cached
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)
set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {img : Image} {b : BootConfig} {s t u v w : State} {r : FreeRAM} {xs : List PAddr}
    {a z old : PAddr} {x : BitVec 32} {m n : Memory} {d : Nat}
open Iris.BI Iris.ProofMode
variable {root : PAddr} {real : BootImage} {l : BitVec 8} {used : List PAddr} {i : Nat}

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

variable {y : Pool.Transfer.Pools.View}

theorem calls (elf : Next.ImageOK img) (room : AllocEntry.Room d) (low : 48 ≤ d)
    (history : Refill.History := Refill.History.first b) :
    Loop.Calls (supply (GF := GF) y img b root real history) cpu cfg b rsw root d l where
  prepare h w := ⟨h.1.stack p w (AllocEntry.Success.stackBound room),
    h.2.1.stack p w (Boot.rootBelow room.frame),h.2.2.1.stack p w (Boot.rootBelow room.frame),
    h.2.2.2⟩
  release h w free := ⟨h.1.release p w,h.2.1.release p h.1.frame h.2.2.1 w,
    h.2.2.2.1.release p h.1.frame w free,h.2.2.2.2⟩
  invoke := invoke cpu hc image p cov ram elf room low

omit [BootWindow] hc image ram in
theorem batch (img : Image) (real : BootImage) (fund : Captured.Supply b (Mapping.remaining b) r)
    (receipt : Refill.Receipt b t) (hit : Refill.granted b)
    (lo : Bare.entryPC.toNat ≤ (Refill.block b).toNat)
    (hi : (Refill.block b).toNat + 4096 ≤ linearLimit) :
    Loop.Sequence (supply (GF := GF) y img b (Refill.block b) real)
      (initial r (Refill.block b) old) (pending (Refill.block b)) (finish (initial r (Refill.block b) old)) :=
  sequence y img real (siblings p fund cov receipt hit lo hi)
    (separated (receipt.interior hit).toBlock)

end M0.Runtime.Kspace.Table.Cached
