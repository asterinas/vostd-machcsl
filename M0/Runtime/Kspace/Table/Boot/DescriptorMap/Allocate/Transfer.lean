import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Allocate.Carry

/-! Release and recheck as one operation. Its postcondition separates
the machine-level comparison from the source of the new frame. -/
namespace M0.Runtime.Kspace.Table.Boot.DescriptorMap.Allocate
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open Linear
open Cursor.Child (arg refPtr)
open Report (Word)

set_option maxHeartbeats 3200000
set_option maxRecDepth 65536

variable {owner : PAddr}
variable {b : BootConfig} {s t u v w y z c : State} {a fresh word old limit source lo hi : PAddr}
    {img : Image} {x : BitVec 32} {i d : Nat} {xs : List PAddr}

variable {l : BitVec 8} {rank order : PAddr}

def transferRows := Cursor.Child.Advance.releaseRows ++ Cursor.Child.Advance.checkRows

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem transfer (out : Returned img b owner s v a fresh old word l rank d source hi xs)
    (range : Interval s order lo hi) (layout : Cursor.New.Layout d)
    (ranks : rank = 1 ∨ rank = 2) (away : a ∉ xs) (diff : fresh ≠ a)
    (mapped : Memset.Region b.ram fresh 4096) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Cursor.Child.afterPC
      iprop(v.own cpu ∗ block fresh 4096 (fun _ => 0)) transferRows
      (Cursor.Child.Advance.target (Cursor.Child.Advance.descend rank order lo hi))
      iprop(∃ z : State, ⌜Survey img b owner s z a fresh (old-4096) word (l-1) order d source lo hi xs
        (Cursor.Child.Advance.descend rank order lo hi)⌝ ∗
        z.own cpu ∗ block fresh 4096 (fun _ => 0)) := by
  have ready := out.ready ranks
  have moved := Cursor.Child.Advance.post ready
  have release := Cursor.Child.Advance.run (rsw := rsw) cpu hc image p cov ram ready layout
  let page := block (GF := GF) fresh 4096 (fun _ => 0)
  have first : Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Cursor.Child.afterPC
      iprop(v.own cpu ∗ page) Cursor.Child.Advance.releaseRows Cursor.Find.entry
      iprop(∃ z : State, ⌜Cursor.Child.Advance.Post b v z a fresh ∧
        Live img b owner s z a fresh (old-4096) word (l-1) order d source lo hi xs⌝ ∗ z.own cpu ∗ page) := by
    apply (release.frame page).consequence .rfl
    unfold State.own
    iintro ⟨⟨Hr,Hm⟩,Hp⟩
    ihave %live := out.live (GF := GF) moved p layout away diff range ranks $$ Hm
    iexists Cursor.Child.Advance.reentered b v a fresh rank
    iframe Hr Hm Hp
    ipureintro
    exact ⟨moved,live⟩
  apply first.bind (own := fun z : State => iprop(z.own cpu ∗ page))
  intro z info
  obtain ⟨w,path,checked⟩ := Cursor.Child.Advance.probe (rsw := rsw) cpu hc image p cov ram
    info.2.held (out.check info.1 ranks range) mapped
  apply path.consequence .rfl
  iintro H
  iexists w
  iframe H
  ipureintro
  exact info.2.checked checked

end M0.Runtime.Kspace.Table.Boot.DescriptorMap.Allocate
