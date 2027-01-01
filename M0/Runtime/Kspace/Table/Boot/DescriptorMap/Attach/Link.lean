import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Attach.Proof

/-! The CursorMut::map call returns to the guard publication code with
both table pages and the ownership of every unspent page. -/
namespace M0.Runtime.Kspace.Table.Boot.DescriptorMap.Attach
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open Linear DirectMap
open Cursor.Dfs.Start (Depth)
open Report (Word)

set_option maxHeartbeats 3000000
set_option maxRecDepth 65536

variable {b : BootConfig} {s t u v w z c : State} {a child word : PAddr}
    {img : Image} {inv : Cached.Inventory} {l : Depth} {i : Nat}
    {g : Cursor.New.Pack.Guard} {real : BootImage}

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem run {n} (elf : Kspace.Next.ImageOK img) (h : Ready img b v a child word l inv i n)
    (f : Bytes := fun _ => 0) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg AllocEntry.allocatePC
      iprop((tested v child l).own cpu ∗ block child 4096 f ∗ real.pool inv.pool.free)
      rows Vacancy.resumePC
      iprop(∃ z : State, ⌜Attached img b v z a child word l inv n⌝ ∗ z.own cpu ∗
        block child 4096 (page inv i f) ∗ block (fresh inv) 4096 (fun _ => 0) ∗
        real.pool (spent inv).pool.free) :=
  valid (rsw := rsw) (real := real) cpu hc image p cov ram f elf h

end M0.Runtime.Kspace.Table.Boot.DescriptorMap.Attach
