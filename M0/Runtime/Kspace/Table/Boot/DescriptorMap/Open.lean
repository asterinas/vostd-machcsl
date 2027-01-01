import M0.Runtime.Kspace.Table.Boot.DescriptorMap.After
import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Allocate.Finish

/-! Join the level-three, level-two and level-one cases at the
second return site of Cursor::new. All branches preserve a separate
copy of every page outside the selected descriptor subtree. -/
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

theorem acquire (elf : Kspace.Next.ImageOK img) (small : Cursor.wide b.limit = false)
    (h : Probed img b s t r a x word) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg (lockPC b)
      iprop(t.own cpu ∗ block (t.regs.get 9) 4096 (fun _ => 0) ∗ real.pool (unspent b r a).free)
      acquireRows DirectMap.Next.returnPC
      iprop(∃ z : State, ⌜Opened img b s z r a x word (t.regs.get 9)⌝ ∗
        z.own cpu ∗ reserved b real r a (t.regs.get 9)) := by
  cases go : lower b
  · exact Replay.Program.embedTransition (takeExisting cpu hc image p cov ram small h go)
      (List.subset_append_left ..)
  apply Replay.Program.embedTransition _ more
  have beginPath := takeNew (rsw := rsw) (real := real) cpu hc image p cov ram elf small h go
  refine beginPath.bind (own := fun v : State => iprop(v.own cpu ∗
    block (t.regs.get 9) 4096 (Allocate.page b r a) ∗ block (Allocate.child b r a) 4096
    (fun _ => 0) ∗ real.pool (Allocate.rest b r a).free)) ?_
  intro v result
  have advance := Allocate.finish (rsw := rsw) (real := real) cpu hc image p cov ram elf small h result
  have tail := advance.bindFrame
    (own := fun u : State => iprop(u.own cpu ∗ block (Allocate.guardPage b r a) 4096
      (fun _ => 0) ∗ Allocate.residual b real r a))
    (block (t.regs.get 9) 4096 (Allocate.page b r a))
    (fun _ locked => after cpu hc image p cov ram small h go locked)
  apply tail.consequence _ .rfl
  iintro ⟨Hv,Hparent,Hchild,Hp⟩
  iframe Hv Hchild Hp Hparent

theorem rejoin (elf : Kspace.Next.ImageOK img) (small : Cursor.wide b.limit = false)
    (h : Probed img b s t r a x word) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg (lockPC b)
      iprop(t.own cpu ∗ Fill.owned b real r a word) acquireRows DirectMap.Next.returnPC
      iprop(∃ z : State, ⌜Opened img b s z r a x word (t.regs.get 9)⌝ ∗
        z.own cpu ∗ owned b real r a word (t.regs.get 9)) := by
  have path := acquire (rsw := rsw) (real := real) cpu hc image p cov ram elf small h
  apply (path.frame (rest b r a word (t.regs.get 9))).consequence
  · iintro ⟨Ht,H⟩
    have view := h.owned (GF := GF) real
    unfold assets at view
    icases view.1 $$ H with ⟨Hn,Hp,Hr⟩
    iframe Ht Hn Hp Hr
  iintro ⟨⟨%z,%ok,Hz,Hn⟩,Hr⟩
  iexists z
  unfold owned
  iframe Hz Hn Hr
  ipureintro
  exact ok

end M0.Runtime.Kspace.Table.Boot.DescriptorMap
