import M0.Runtime.Kspace.Table.Boot.Occupy
import M0.Runtime.Kspace.Table.DirectMap.PTE.Item.Link
import M0.Runtime.Kspace.Table.DirectMap.PTE.Item.Client
import MachCSL.Binary.Bind

/-! From the first vacant-slot decision through unpacking the
untracked item for PteTrait::from_repr. The page itself remains
unchanged even after the descriptor records its first entry. -/
namespace M0.Runtime.Kspace.Table.Boot
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap.PTE

set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {img : Image} {b : BootConfig} {s t u : State} {r : FreeRAM}
    {a : PAddr} {x : BitVec 32} {real : BootImage}

def leafRows := DirectMap.Replace.rows ++ (Vacant.rows ++ Item.rows)

theorem leafSize : leafRows.length = 112 ∧ (leafRows.map Prod.fst).Nodup := by decide +kernel

def AtEncoder (img : Image) (b : BootConfig) (s t : State) (r : FreeRAM) (a : PAddr)
    (x : BitVec 32) :=
  Inspected img b s r a x ∧ ∃ u v,
    DirectMap.Replace.Post s u (a+4096) cursorDepth b.limit 0 ∧
    Vacant.Post b u v (a+4096) cursorDepth b.limit 0 0 ∧ Item.Post v t cursorDepth b.limit

theorem Counted.ready (h : Counted img b t r a x) (p : Plan b)
    (cov : Descriptor.covered b) (small : Cursor.wide b.limit = false) :
    Item.Ready t cursorDepth b.limit := by
  obtain ⟨_,prior,_,setup,count⟩ := h
  obtain ⟨guard,request,_⟩ := prior.arguments p cov small
  exact Item.fromCount p cursorRoom guard.frame request setup count

theorem AtEncoder.fields (h : AtEncoder img b s t r a x) (p : Plan b)
    (cov : Descriptor.covered b) (small : Cursor.wide b.limit = false) :
    Cursor.Lock.Held b t.mem (a+4096) b.limit ∧
    Report.Word t.mem (Slot.pa b a 0) 2 256 ∧
    Report.Word t.mem (Slot.pa b (a+4096) 0) 2 1 ∧
    t.regs.get 10 = Setup.sp cursorDepth + 8 ∧
    t.regs.get 11 = 3 ∧ t.regs.get 1 = Item.returnPC ∧ Item.Fields t.mem cursorDepth := by
  obtain ⟨seen,u,v,prior,out,post⟩ := h
  have counted : Counted img b v r a x := ⟨u,⟨s,seen,prior⟩,out⟩
  obtain ⟨guard,parent,child,_⟩ := counted.fields p cov small
  have low : (physical (Setup.sp cursorDepth + 8)).toNat + 16 ≤
      initStackPA.toNat + initStackSize := by decide +kernel
  have below := Nat.le_trans low Cursor.Dfs.Root.stackBelow
  obtain ⟨_,⟨_,_,_,closed,_⟩,_⟩ := seen.edits small
  exact ⟨guard.keep p post.writes low,
    post.writes.keep parent (.inl (Nat.le_trans below (closed.frame.afterDataAt p 0 (by decide)))),
    post.writes.keep child (.inl (Nat.le_trans below (guard.frame.afterDataAt p 0 (by decide)))),
    post.arg,by rw [post.level,DirectMap.first,small]; rfl,post.ra,post.fields⟩

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b)
    (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem prepareLeaf (h : Inspected img b s r a x) (yes : enough b = true)
    (small : Cursor.wide b.limit = false) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg (boundaryPC b)
      iprop(s.own cpu ∗ remaining b real r a) leafRows KA.pteFromRepr
      iprop(∃ t : State, ⌜AtEncoder img b s t r a x⌝ ∗ t.own cpu ∗ remaining b real r a) := by
  apply (replace (rsw := rsw) cpu hc image p cov ram h yes small).bind
    (own := fun u : State => iprop(u.own cpu ∗ remaining b real r a))
  intro u first
  have prior : Replacing img b u r a x := ⟨s,h,first⟩
  apply (occupy (rsw := rsw) cpu hc image p cov ram prior small).bind
    (own := fun v : State => iprop(v.own cpu ∗ remaining b real r a))
  intro v second
  have counted : Counted img b v r a x := ⟨u,prior,second⟩
  have item := Item.run cpu hc image (Tree.access cpu hc b rsw) (counted.ready p cov small)
  apply (item.frame _).consequence .rfl
  iintro ⟨⟨%t,%out,Ht⟩,Hpage⟩
  iexists t
  iframe Ht Hpage
  ipureintro
  exact ⟨h,u,v,first,second,out⟩

end M0.Runtime.Kspace.Table.Boot
