import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Move
import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Drop.Link
import M0.Runtime.Kspace.Table.Boot.Install.Series.Guards

/-! At the size or table boundary, expose the original guard and
every live descriptor. An exhausted range reaches the destructor ABI. -/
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

open DirectMap
open Cursor.Dfs.Start (Depth)
variable {parent : PAddr} {l : Depth} {page : Page}

open Install.Series (guardIndex)
open DirectMap.Drop (tag)
open PadIntegral (Read)

theorem guardOrder (small : Cursor.wide b.limit = false)
    (le : page.tag ≤ (livePage b).tag) :
    page.tag ≠ (livePage b).tag → guardIndex page < (guard b).index := by
  intro ne
  have lt : page.tag.toNat < (livePage b).tag.toNat :=
    Nat.lt_of_le_of_ne le (fun eq => ne (BitVec.eq_of_toNat_eq eq))
  have index : (guard b).level.toNat = (guard b).index + 1 := by
    generalize guard b = g
    rcases g.cases with rfl|rfl|rfl|rfl <;> rfl
  rw [liveTag small,index] at lt
  have pos : 0 < page.tag.toNat := by
    cases page with
    | base => decide +kernel
    | large d => cases d <;> decide +kernel
  unfold guardIndex
  omega

theorem tags {q : Install.Series.Request} {root : PAddr} (done : Install.Series.Result b q u v i)
    (before : View b u.mem root)
    (small : Cursor.wide b.limit = false) (lock : q.lock = livePage b) (le : q.page.tag ≤ (livePage b).tag) :
    TagWrites (guard b) u.mem v.mem := by
  intro j hi x old
  by_cases eq : j = guardIndex q.page
  · subst j
    have active := done.after.active
    change Read _ _ (Install.Leaf.cursorBase + Check.slotOffset q.page) _ _ at active
    rw [Install.Series.guardTag] at active
    refine ⟨_,active,?_⟩
    intro ge
    have same : q.page.tag = (livePage b).tag :=
      Classical.byContradiction fun ne => Nat.not_lt.mpr ge (guardOrder small le ne)
    have no : ¬ Forward.Advance.crosses q.page q.lock (q.address (i-1)) := by
      rw [lock]
      exact fun h => h.1 same
    have tagEq : guardIndex q.page = (guard b).index := by
      rw [guardIndex,same,liveTag small]
      generalize guard b = g
      rcases g.cases with rfl|rfl|rfl|rfl <;> rfl
    rw [tagEq] at old
    have initial : Read imageBank u.mem (tag cursorDepth (guard b).index) 8 1 := before.active
    exact (ite_eq_right no).trans (Prod.mk.inj (Option.some.inj (initial.2.symm.trans old.2))).1
  exact ⟨_,done.frame.tagAt hi eq old,fun _ => rfl⟩

theorem afterAnchor {q : Install.Series.Request} {root : PAddr}
    (done : Install.Series.Result b q u v i) (p : Plan b) (small : Cursor.wide b.limit = false)
    (old : Anchor b u.mem root) (frame : Slot.Frame b q.node) (lock : q.lock = livePage b)
    (last : q.stop = descriptorEnd b) (le : q.page.tag ≤ (livePage b).tag) :
    Anchor b v.mem root := by
  refine ⟨⟨done.frame.header p frame old.original.held,old.original.mapped⟩,
    updateView old.view (tags done old.view small lock le) ?_ ?_ ?_ ?_⟩
  · exact done.frame.ptrAt (guard b).bound old.view.descriptor
  · exact done.frame.beginAt old.view.beginAt
  · rw [← last]; exact done.after.fields.stop
  rw [← liveLevel small,← lock]
  exact done.after.fields.current

theorem Applied.anchor (h : Applied img b t v r a word parent) (p : Plan b)
    (small : Cursor.wide b.limit = false) (region : Backed b) :
    Anchor b v.mem (node b r a parent) ∧
    (double b = true → Header b v.mem (Attach.fresh (inventory b r a)) 2) := by
  obtain ⟨_,d,done⟩ := h.trace
  refine ⟨afterAnchor done p small d.anchor d.held.frame rfl rfl (widthBound p small region),?_⟩
  intro two
  have middle := d.middle two
  exact ⟨done.frame.header p d.held.frame middle.held,middle.mapped⟩

theorem Applied.dropReady (h : Applied img b t v r a word parent) (p : Plan b)
    (small : Cursor.wide b.limit = false) (region : Backed b) (last : bytesLeft b = 0) :
    DescriptorMap.Drop.Ready b v (node b r a parent) := by
  have anchor := (h.anchor p small region).1
  obtain ⟨_,_,done⟩ := h.trace
  obtain ⟨z,iter⟩ := done.after.iterated
  refine ⟨iter.ready.room,by decide +kernel,?_,?_,anchor.view⟩
  · rw [iter.done last]; exact iter.ready.space
  rw [iter.done last]
  exact iter.ready.stack

end M0.Runtime.Kspace.Table.Boot.DescriptorMap
