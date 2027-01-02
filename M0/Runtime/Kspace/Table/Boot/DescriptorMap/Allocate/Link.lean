import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Allocate.Proof
import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Missing

/-! The descriptor map consumes the first still-pending page. The initial
cache order, the second page's freshness and the active guard come
from the completed direct-map traversal. -/
namespace M0.Runtime.Kspace.Table.Boot.DescriptorMap.Allocate
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open Linear
open Cursor.Child (arg refPtr)
open Report (Word)

set_option maxHeartbeats 3200000
set_option maxRecDepth 65536

variable {b : BootConfig} {s t u v w y z c : State} {a fresh word old limit source lo hi : PAddr}
    {img : Image} {x : BitVec 32} {i d : Nat} {xs : List PAddr}

open Linear.Fill
variable {r : FreeRAM} {real : BootImage}

def child (b : BootConfig) (r : FreeRAM) (a : PAddr) : PAddr :=
  (reserve b r a).pending.headD 0

def page (b : BootConfig) (r : FreeRAM) (a : PAddr) : Bytes :=
  installed (index b) (child b r a)

def rest (b : BootConfig) (r : FreeRAM) (a : PAddr) : FreeRAM :=
  (unspent b r a).takeRange (child b r a) 4096

abbrev pendingTail (b : BootConfig) (r : FreeRAM) (a : PAddr) :=
  (reserve b r a).pending.tail.reverse

structure Allocated (img : Image) (b : BootConfig) (t v : State) (r : FreeRAM) (a word : PAddr) : Prop
    extends Returned img b a t v (t.regs.get 9) (child b r a) (reserve b r a).count word
      (Cursor.Lock.byteLevel b.limit) 2 cursorDepth DirectMap.Next.location (descriptorEnd b) (pendingTail b r a) where
  origin : ∃ y, Cursor.Child.Missing b t (t.regs.get 9) b.limit y cursorDepth
    DirectMap.Next.location (descriptorStart b) (descriptorEnd b) (index b)
  pair : ∃ second xs, Pair b r a (t.regs.get 9) (child b r a) second xs

theorem inputs (p : Plan b) (cov : Descriptor.covered b) (small : Cursor.wide b.limit = false)
    (h : Probed img b s t r a x word) :
    Inputs img b a t (t.regs.get 9) (child b r a) (reserve b r a).count word (pendingTail b r a) ∧
      ∃ second xs, Pair b r a (t.regs.get 9) (child b r a) second xs := by
  obtain ⟨stock,gp,away,first,second,xs,pair⟩ := h.resources p cov small
  have eq : child b r a = first := by rw [child,pair.order]; rfl
  rw [eq,pendingTail,pair.order]
  rw [Remaining,pair.order,List.reverse_cons] at stock
  rw [pair.order,List.reverse_cons] at away
  exact ⟨⟨gp,h.page.2.2,pair.one.2.1,stock,away,pair.firstSpent⟩,second,xs,pair⟩

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem run (elf : Kspace.Next.ImageOK img) (small : Cursor.wide b.limit = false)
    (h : Probed img b s t r a x word) (req : Requested b t u) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg AllocEntry.allocatePC
      iprop(u.own cpu ∗ block (t.regs.get 9) 4096 (fun _ => 0) ∗ real.pool (unspent b r a).free)
      rows Cursor.Child.afterPC
      iprop(∃ v : State, ⌜Allocated img b t v r a word⌝ ∗ v.own cpu ∗
        block (t.regs.get 9) 4096 (page b r a) ∗ block (child b r a) 4096 (fun _ => 0) ∗
        real.pool (rest b r a).free) := by
  obtain ⟨initial,second,xs,pair⟩ := inputs p cov small h
  obtain ⟨y,request⟩ := req
  have path := valid (rsw := rsw) (real := real) cpu hc image p cov ram elf initial (Request.ofFirst p request)
    (by decide +kernel) pair.one
  unfold Binary.Contract.Valid at path
  dsimp only [contract] at path
  apply path.consequence .rfl
  unfold page rest
  iintro ⟨%v,%out,H⟩
  iexists v
  iframe H
  ipureintro
  exact ⟨out,⟨y,request.origin⟩,second,xs,pair⟩

end M0.Runtime.Kspace.Table.Boot.DescriptorMap.Allocate
