import M0.Runtime.Kspace.Table.Boot.KernelMap.Allocate

/-! Combine the constructor entry, the two PTE probes and the two
allocations. Retain the root and both updated page tables alongside
the empty leaf page and the new pool. -/
namespace M0.Runtime.Kspace.Table.Boot.KernelMap
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open DescriptorMap.Regions (kernelLength)
open Iris Iris.BI Iris.ProofMode
open Report (Word)

set_option maxHeartbeats 3000000
set_option maxRecDepth 65536

variable {b : BootConfig} {s t u z : State} {a child : PAddr} {f : Bytes}
open DescriptorMap
open DescriptorMap.Attach (spent fresh)
open DescriptorMap.Regions (location)
open Linear Linear.Fill

variable {v w : State} {img : Image} {word : PAddr} {inv : Cached.Inventory} {real : BootImage}

def program := requestRows ++ allocationRows

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def tables (real : BootImage) (a child : PAddr) (f : Bytes) (inv : Cached.Inventory) : IProp GF :=
  iprop(block a 4096 f ∗ block child 4096 (parentPage inv) ∗
    block (fresh inv) 4096 (middlePage inv) ∗ block (leaf inv) 4096 (fun _ => 0) ∗
    real.pool (remaining inv).pool.free)

variable [BootWindow] {cfg : MConf} {rsw : Nat → BitVec 2}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (image : imageBank.Within machine.ram)
    (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem verify (elf : Kspace.Next.ImageOK img) (h : Called s t)
    (root : TableRoot t.mem a) (aligned : a.toNat % 4096 = 0)
    (lookup : Cursor.Find.Lookup b.ram a child f 511)
    (small : Cursor.wide b.limit = false) (idle : IdleChild b t.mem child)
    (gp : t.regs.get 3 = KA.cpuLocal) (funds : Budget img b t.mem a child word inv)
    (enough : 2 ≤ inv.pending.length) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg KA.cursorNew
      iprop(t.own cpu ∗ block a 4096 f ∗ block child 4096 (fun _ => 0) ∗ real.pool inv.pool.free)
      program Cursor.Lock.savePC
      iprop(∃ w : State, ⌜Locked img b t w a child word f inv⌝ ∗
        w.own cpu ∗ tables real a child f inv) := by
  have start := enter (rsw := rsw) cpu hc image p cov ram h root aligned lookup small idle
  have first : Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg KA.cursorNew
      iprop(t.own cpu ∗ block a 4096 f ∗ block child 4096 (fun _ => 0) ∗ real.pool inv.pool.free)
      requestRows AllocEntry.allocatePC
      iprop(∃ u : State, ⌜AtAllocate b t u a child f⌝ ∗ u.own cpu ∗
        block a 4096 f ∗ block child 4096 (fun _ => 0) ∗ real.pool inv.pool.free) := by
    apply (start.frame (real.pool inv.pool.free)).consequence
    · iintro ⟨Ht,Hroot,Hchild,Hpool⟩
      iframe Ht Hroot Hchild Hpool
    iintro ⟨⟨%u,%out,Hu,Hroot,Hchild⟩,Hpool⟩
    iexists u
    iframe Hu Hroot Hchild Hpool
    ipureintro
    exact out
  apply first.bind (own := fun u : State => iprop(u.own cpu ∗ block a 4096 f ∗
    block child 4096 (fun _ => 0) ∗ real.pool inv.pool.free))
  intro u req
  have path := allocate (rsw := rsw) (real := real) cpu hc image p cov ram elf small req gp funds enough
  apply (path.frame (block a 4096 f)).consequence
  · iintro ⟨Hu,Hroot,Hchild,Hpool⟩
    iframe Hu Hchild Hpool Hroot
  unfold tables
  iintro ⟨⟨%w,%out,Hw,Hleaf,Hmiddle,Hparent,Hpool⟩,Hroot⟩
  iexists w
  iframe Hw Hroot Hparent Hmiddle Hleaf Hpool
  ipureintro
  exact out

end M0.Runtime.Kspace.Table.Boot.KernelMap
