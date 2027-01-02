import M0.Runtime.Kspace.Table.Boot.Linear.Tail
import M0.Runtime.Kspace.Table.DirectMap.Enter.Spec
import M0.Runtime.Kspace.Table.Loop.ISA

/-! Enter the first sub-GiB mapping request. Both possible request
levels differ from the locked cursor level. The prologue only spills
below the cursor and leaves the completed table and its guards live. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open DirectMap

set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

variable {origin : Memory} {gp : PAddr} {b : BootConfig} {s t : State} {a word : PAddr} {i : Nat} {l : Page}

theorem tailTarget (b : BootConfig) :
    DirectMap.Enter.target b.limit (tailPage b) = DirectMap.Enter.anotherPC := by
  unfold tailPage
  split
  · exact DirectMap.Enter.target_second _
  · exact DirectMap.Enter.target_base _

theorem TailRequest.enter (h : TailRequest b s l) (base : Cursor.Range b.limit)
    (live : Live origin b s.mem a word (count b)) :
    DirectMap.Enter.ReadyAt s (a+4096) cursorDepth b.limit (offset (count b)) l := by
  have bound := Linear.range base (Nat.le_refl (count b))
  refine ⟨cursorRoom,base,by decide +kernel,h.space,h.stack,h.cursor,h.arg,
    ⟨h.present,h.level,h.flags,h.kind,h.address⟩,live.cursor.object,?_,h.fits,
      DirectMap.Enter.levelBound bound h.fits⟩
  rw [BitVec.ult_iff_toNat_lt,bound.address,base.endAt]
  have balance := bound.account
  have fit := (Page.fits_iff.mp h.fits).1
  have pos : 0 < l.width := by
    cases l with
    | base => decide +kernel
    | large d => cases d <;> decide +kernel
  omega

theorem Done.descend (h : Done origin b s a word gp) (base : Cursor.Range b.limit)
    (nonzero : b.limit.toNat % 2^30 ≠ 0) :
    DirectMap.Enter.ReadyAt s (a+4096) cursorDepth b.limit (offset (count b)) (tailPage b) :=
  (h.tailRequest base nonzero).2.enter base h.live

theorem Live.belowCursor {m n : Memory} {q : PAddr} {k : Nat}
    (h : Live origin b m a word i) (p : Plan b) (edit : Writes m n q k)
    (low : q.toNat + k ≤ initStackPA.toNat + cursorDepth) :
    Live origin b n a word i := by
  have stack : q.toNat + k ≤ initStackPA.toNat + initStackSize :=
    Nat.le_trans low (by decide +kernel)
  have after {r} (frame : Slot.Frame b r) :=
    Nat.le_trans stack (Nat.le_trans Cursor.Dfs.Root.stackBelow (frame.afterDataAt p 0 (by decide)))
  refine ⟨h.rootSlot.after edit (.inl (Nat.le_trans low (by decide +kernel))),
    h.region,?_,h.held.keep p edit stack,
    edit.keep h.parent (.inl (after h.root)),edit.keep h.child (.inl (after h.held.frame)),
    h.isa.stack edit (Nat.le_trans low (by decide +kernel)),
    (fun diff node => (h.siblings diff node).below p edit (Nat.le_trans stack Cursor.Dfs.Root.stackBelow)),
    (fun away pages => (h.pages away pages).stack p edit (Nat.le_trans stack (by decide +kernel))),
    fun ro => Next.keepReadOnly edit (h.constants ro) (Nat.le_trans stack (by decide +kernel)),
    edit.has h.guardWord,h.slotRef.below p edit stack⟩
  apply h.cursor.keep cursorRoom
  intro addr sz x old lo _
  exact edit.keep old (.inl (Nat.le_trans low (by omega)))

theorem Done.descended (h : Done origin b s a word gp) (p : Plan b)
    (post : DirectMap.Enter.PostAt s t (a+4096) cursorDepth b.limit (offset (count b)) (tailPage b)) :
    Live origin b t.mem a word (count b) :=
  h.live.belowCursor p post.writes (by decide +kernel)

end M0.Runtime.Kspace.Table.Boot.Linear
