import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Split

/-! The upper-level case merely borrows its PTE page. On the
lower branch, start allocation with the two distinct pages
guaranteed by the direct-map remainder. -/
namespace M0.Runtime.Kspace.Table.Boot.DescriptorMap
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open Linear Linear.Fill
open Report (Word)

set_option maxHeartbeats 2600000
set_option maxRecDepth 65536

variable {b : BootConfig} {s t u v w z : State} {a word child : PAddr}
    {img : Image} {r : FreeRAM} {x y : BitVec 32} {real : BootImage} {i d : Nat}

open Cursor.New
variable {g : Pack.Guard} {inv : Cached.Inventory}

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem takeExisting (small : Cursor.wide b.limit = false) (h : Probed img b s t r a x word)
    (stop : lower b = false) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg (lockPC b)
      iprop(t.own cpu ∗ block (t.regs.get 9) 4096 (fun _ => 0) ∗ real.pool (unspent b r a).free)
      publishRows DirectMap.Next.returnPC
      iprop(∃ z : State, ⌜Opened img b s z r a x word (t.regs.get 9)⌝ ∗
        z.own cpu ∗ reserved b real r a (t.regs.get 9)) := by
  obtain ⟨z,path,done⟩ := publish (rsw := rsw) cpu hc image p cov ram small h stop
  apply (path.frame (real.pool (unspent b r a).free)).consequence
  · iintro ⟨Ht,Hn,Hp⟩
    iframe Ht Hn Hp
  iintro ⟨⟨Hz,Hn⟩,Hp⟩
  iexists z
  iframe Hz
  isplitl []
  · ipureintro
    simp only [Opened,node,guard,inventory,stop,Bool.false_eq_true,ite_false]
    exact done
  iapply (existing real r a (t.regs.get 9) stop).2
  iframe Hn Hp

theorem takeNew (elf : Kspace.Next.ImageOK img) (small : Cursor.wide b.limit = false)
    (h : Probed img b s t r a x word) (go : lower b = true) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg (lockPC b)
      iprop(t.own cpu ∗ block (t.regs.get 9) 4096 (fun _ => 0) ∗ real.pool (unspent b r a).free)
      (Cursor.Child.rows ++ Allocate.rows) Cursor.Child.afterPC
      iprop(∃ v : State, ⌜Allocate.Allocated img b t v r a word⌝ ∗ v.own cpu ∗
        block (t.regs.get 9) 4096 (Allocate.page b r a) ∗
        block (Allocate.child b r a) 4096 (fun _ => 0) ∗ real.pool (Allocate.rest b r a).free) := by
  obtain ⟨u,path,req⟩ := request (rsw := rsw) cpu hc image p cov ram small h go
  have run := Allocate.run (rsw := rsw) (real := real) cpu hc image p cov ram elf small h req
  refine Binary.path.append ?_ run
  apply (path.frame (real.pool (unspent b r a).free)).consequence
  · iintro ⟨Ht,Hn,Hp⟩
    iframe Ht Hn Hp
  iintro ⟨⟨Hu,Hn⟩,Hp⟩
  iframe Hu Hn Hp

end M0.Runtime.Kspace.Table.Boot.DescriptorMap
