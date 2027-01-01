import M0.Runtime.Kspace.Table.Boot.Linear.Fill.Result

/-! Preserve the two upper descriptors across the delayed allocation.
The callback increments the middle count. A later base-page insertion
can only change the count of the child. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear.Fill
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap

set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {b : BootConfig} {s t z w v y : State} {a word : PAddr}
    {img : Image} {r : FreeRAM}

open Report (Word)
open PadIntegral (Read)
variable {u : State} {x : BitVec 32} {m n : Memory} {child : PAddr}

structure Ancestors (b : BootConfig) (m : Memory) (r : FreeRAM) (a : PAddr) : Prop where
  parents : TailParents b m a
  siblings : Siblings b m r a
  middle : ∃ size, TailMiddle b m (newPage b r a) size

theorem Ancestors.transfer (h : Ancestors b m r a) (p : Plan b)
    (keep : ∀ {addr}, Slot.Frame b addr →
      (addr = a ∨ addr = a+4096 ∨ addr = newPage b r a ∨ addr ∉ (result b r a).cache.pending) →
      Retains b m n addr) :
    Ancestors b n r a := by
  obtain ⟨size,mid⟩ := h.middle
  refine ⟨h.parents.transfer p ?_,?_,size,mid.transfer p (keep mid.frame (.inr (.inr (.inl rfl))))⟩
  · intro addr frame eq
    exact keep frame (eq.imp_right Or.inl)
  intro c hit diff
  obtain ⟨away,node⟩ := h.siblings c hit diff
  exact ⟨away,node.transfer p (keep node.frame (.inr (.inr (.inr away))))⟩

theorem Ancestors.stack (h : Ancestors b m r a) (p : Plan b)
    (edit : Writes m n initStackPA initStackSize) : Ancestors b n r a := by
  apply h.transfer p
  intro addr frame _ q width val old low _
  exact edit.keep old (.inl (Nat.le_trans Cursor.Dfs.Root.stackBelow
    (Nat.le_trans (frame.afterDataAt p 0 (by decide)) low)))

theorem Ancestors.basePages (h : Ancestors b m r a) (p : Plan b)
    (edit : ChildKeeps b child m n) (frame : Slot.Frame b child)
    (pending : child ∈ (result b r a).cache.pending)
    (root : child ≠ a) (parent : child ≠ a+4096) (distinct : child ≠ newPage b r a) :
    Ancestors b n r a := by
  apply h.transfer p
  intro addr outer eq q width val old low high
  have neq : child ≠ addr := by
    rcases eq with rfl|rfl|rfl|away
    · exact root
    · exact parent
    · exact distinct
    exact fun eq => away (eq ▸ pending)
  have gap := AllocEntry.Success.slotsApart p outer frame neq
  exact edit.headers old (Nat.le_trans Cursor.Dfs.Root.stackBelow
    (Nat.le_trans (outer.afterDataAt p 0 (by decide)) low)) (by unfold apart at gap ⊢; omega)

theorem Published.away (h : Published img b s z r a word) (p : Plan b)
    (cov : Descriptor.covered b) (entry : Reached img b w u r a x word) :
    nestedPage b r a ≠ a ∧ nestedPage b r a ≠ a+4096 ∧ nestedPage b r a ≠ newPage b r a := by
  obtain ⟨_,_,_,_,_,_,hit,_⟩ := h.trace
  obtain ⟨_,eq,_,fresh,diff,_⟩ := hit.pick
  obtain ⟨_,first⟩ := entry.first
  have absent := ((first.install h.cursor.small).1.localPages p cov h.cursor.small).1
  refine ⟨fresh.1,?_,diff⟩
  intro same
  apply absent
  rw [List.mem_reverse]
  apply List.mem_of_mem_tail
  rw [eq,same]
  exact List.mem_cons_self

theorem Published.ancestors (h : Published img b s z r a word) (p : Plan b)
    (more : residue b ≠ 0) (second : nestedPage b r a ≠ a+4096) :
    Ancestors b z.mem r a := by
  obtain ⟨w,_,y,_,_,live,hit,_,packed,input,store,_,back⟩ := h.trace
  obtain ⟨_,_,_,fresh,diff,served⟩ := hit.pick
  have before := live.state
  have frame := input.valid
  have old := before.locked
  have lvl := before.level
  have region := live.cursor.region
  have root := before.rootAway
  have parent := before.parentAway
  rw [tailFrame,ite_eq_left (medium more)] at old lvl region root parent
  rw [tailPage,ite_eq_left (medium more)] at lvl
  have preserve {addr} (f : Slot.Frame b addr) (neq : nestedPage b r a ≠ addr) :
      AllocEntry.Success.Preserved b addr callDepth (secondCall img w (newPage b r a)).mem y.mem :=
    (served.preserved p f cacheRoom.lower).trans
      (packed.preservedFromRequest p f served.input.frame neq callRoom (by decide +kernel))
  obtain ⟨parents,header,siblings,level⟩ := publishNested p before.parents before.siblings frame old
    root parent fresh.1 second diff preserve store.writes store.count
  rw [back.mem]
  exact ⟨parents,siblings,_,header,level lvl,region⟩

end M0.Runtime.Kspace.Table.Boot.Linear.Fill
