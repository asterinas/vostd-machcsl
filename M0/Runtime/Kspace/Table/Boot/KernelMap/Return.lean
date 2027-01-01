import M0.Runtime.Kspace.Table.Boot.KernelMap.Built

/-! Complete the kernel cursor constructor at its own return address,
retaining both installed pointers, the blank leaf and the pool. -/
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

def fullRows := program ++ Cursor.New.Locked.rows

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem publish (h : Called s t) (out : Locked img b t w a child word f inv)
    (gp : t.regs.get 3 = KA.cpuLocal) :
    ∃ z, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Cursor.Lock.savePC
      iprop(w.own cpu ∗ block (leaf inv) 4096 (fun _ => 0)) Cursor.New.Locked.rows DescriptorMap.Regions.returnPC
      iprop(z.own cpu ∗ block (leaf inv) 4096 (fun _ => 0)) ∧
      Built img b t z a child word f inv := by
  obtain ⟨z,path,post⟩ := Cursor.New.Locked.run (rsw := rsw) cpu hc image p cov ram
    out.ready out.rest.mapped h.stack out.saved
  have addr : jumpPc (t.regs.get 1) = DescriptorMap.Regions.returnPC := by rw [h.ra]; decide +kernel
  rw [addr] at path
  exact ⟨z,path,out.built p gp post⟩

theorem build (elf : Kspace.Next.ImageOK img) (h : Called s t)
    (root : TableRoot t.mem a) (aligned : a.toNat % 4096 = 0)
    (lookup : Cursor.Find.Lookup b.ram a child f 511)
    (small : Cursor.wide b.limit = false) (idle : IdleChild b t.mem child)
    (gp : t.regs.get 3 = KA.cpuLocal) (funds : Budget img b t.mem a child word inv)
    (enough : 2 ≤ inv.pending.length) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg KA.cursorNew
      iprop(t.own cpu ∗ block a 4096 f ∗ block child 4096 (fun _ => 0) ∗ real.pool inv.pool.free)
      fullRows DescriptorMap.Regions.returnPC
      iprop(∃ z : State, ⌜Built img b t z a child word f inv⌝ ∗
        z.own cpu ∗ tables real a child f inv) := by
  have first := verify (real := real) (rsw := rsw) cpu hc image p cov ram elf
    h root aligned lookup small idle gp funds enough
  apply first.bind (own := fun w : State => iprop(w.own cpu ∗ tables real a child f inv))
  intro w out
  obtain ⟨z,path,done⟩ := publish (rsw := rsw) cpu hc image p cov ram h out gp
  unfold tables
  apply (path.frame iprop(block a 4096 f ∗ block child 4096 (parentPage inv) ∗
    block (fresh inv) 4096 (middlePage inv) ∗ real.pool (remaining inv).pool.free)).consequence
  · iintro ⟨Hw,Hroot,Hchild,Hmid,Hleaf,Hpool⟩
    iframe Hw Hleaf Hroot Hchild Hmid Hpool
  iintro ⟨⟨Hz,Hleaf⟩,Hroot,Hchild,Hmid,Hpool⟩
  iexists z
  iframe Hz Hroot Hchild Hmid Hleaf Hpool
  ipureintro
  exact done

end M0.Runtime.Kspace.Table.Boot.KernelMap
