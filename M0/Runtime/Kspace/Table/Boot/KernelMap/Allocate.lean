import M0.Runtime.Kspace.Table.Boot.KernelMap.Budget
import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Allocate.Stage

/-! The call uses a new level-two table and a new level-one table.
Release each parent guard after installing its only child pointer. -/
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

theorem choices : Cursor.Child.Advance.descend 2 1 KA.kernelBase stop = true ∧
    Cursor.Child.slotAt 21 KA.kernelBase = 1 := by decide +kernel

def allocationRows := Allocate.stageRows ++ Allocate.secondRows

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem firstStage (elf : Kspace.Next.ImageOK img)
    (small : Cursor.wide b.limit = false) (req : Requested b z u child)
    (probe : Probed t z a child f) (gp : t.regs.get 3 = KA.cpuLocal)
    (h : Budget img b z.mem a child word inv) (enough : 1 ≤ inv.pending.length) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg AllocEntry.allocatePC
      iprop(u.own cpu ∗ block child 4096 (fun _ => 0) ∗ real.pool inv.pool.free)
      Allocate.stageRows Cursor.Child.savePC
      iprop(∃ v : State, ⌜First img b a z v child word inv⌝ ∗ v.own cpu ∗
        block (fresh inv) 4096 (fun _ => 0) ∗ block child 4096 (parentPage inv) ∗
        real.pool (spent inv).pool.free) := by
  obtain ⟨_,sent⟩ := req
  have level : Cursor.Lock.byteLevel b.limit = 3 := by
    rw [Cursor.Lock.byteLevel,Cursor.level,small]; rfl
  have start := h.input (probe.gp.trans gp) enough
  have path := Allocate.stage (rsw := rsw) (real := real) cpu hc image p cov ram elf start
    (Allocate.Request.ofFirst p sent) probe.interval (.inr rfl) (by decide +kernel)
    (Attach.freshAt h.usable enough).1
  rw [level,choices.1] at path
  rw [(Attach.split enough).2.1]
  exact path

theorem secondStage (elf : Kspace.Next.ImageOK img)
    (one : First img b a z v child word inv) (gp : z.regs.get 3 = KA.cpuLocal)
    (h : Budget img b v.mem a (fresh inv) word (spent inv))
    (enough : 2 ≤ inv.pending.length) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Cursor.Child.savePC
      iprop(v.own cpu ∗ block (fresh inv) 4096 (fun _ => 0) ∗ real.pool (spent inv).pool.free)
      Allocate.secondRows Cursor.Lock.savePC
      iprop(∃ w : State, ⌜Last img b a v w word inv⌝ ∗ w.own cpu ∗
        block (leaf inv) 4096 (fun _ => 0) ∗ block (fresh inv) 4096 (middlePage inv) ∗
        real.pool (remaining inv).pool.free) := by
  have more := enoughAfter enough
  have start := h.input (one.gp.trans gp) more
  unfold First at one
  rw [← (Attach.split (inv := inv) (by omega)).2.2] at one
  have path := Allocate.inheritedStage (rsw := rsw) (real := real) cpu hc image p cov ram
    elf start one ⟨cursorRoom,by decide +kernel⟩ (by decide +kernel) (Attach.freshAt h.usable more).1
  rw [choices.2] at path
  rw [remaining,(Attach.split more).2.1]
  exact path

theorem allocate (elf : Kspace.Next.ImageOK img)
    (small : Cursor.wide b.limit = false) (req : AtAllocate b t u a child f)
    (gp : t.regs.get 3 = KA.cpuLocal) (h : Budget img b t.mem a child word inv)
    (enough : 2 ≤ inv.pending.length) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg AllocEntry.allocatePC
      iprop(u.own cpu ∗ block child 4096 (fun _ => 0) ∗ real.pool inv.pool.free)
      allocationRows Cursor.Lock.savePC
      iprop(∃ w : State, ⌜Locked img b t w a child word f inv⌝ ∗ w.own cpu ∗
        block (leaf inv) 4096 (fun _ => 0) ∗ block (fresh inv) 4096 (middlePage inv) ∗
        block child 4096 (parentPage inv) ∗ real.pool (remaining inv).pool.free) := by
  obtain ⟨z,probe,request⟩ := req.trace
  have start := h.atProbe p probe
  have first := firstStage (rsw := rsw) (real := real) cpu hc image p cov ram elf
    small request probe gp start (by omega)
  apply first.bind (own := fun v : State => iprop(v.own cpu ∗ block (fresh inv) 4096 (fun _ => 0) ∗
    block child 4096 (parentPage inv) ∗ real.pool (spent inv).pool.free))
  intro v one
  have stock := start.rest (by omega) one.stock
  have second := secondStage (rsw := rsw) (real := real) cpu hc image p cov ram elf
    one (probe.gp.trans gp) stock enough
  apply (second.frame (block child 4096 (parentPage inv))).consequence
  · iintro ⟨Hv,Hpage,Hparent,Hpool⟩
    iframe Hv Hpage Hpool Hparent
  iintro ⟨⟨%w,%two,Hw,Hleaf,Hmiddle,Hpool⟩,Hparent⟩
  iexists w
  iframe Hw Hleaf Hmiddle Hparent Hpool
  ipureintro
  exact ⟨⟨z,v,probe,one,two⟩,stock.rest (enoughAfter enough) two.stock⟩

end M0.Runtime.Kspace.Table.Boot.KernelMap
