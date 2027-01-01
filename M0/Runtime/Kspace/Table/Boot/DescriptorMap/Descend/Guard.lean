import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Descend.Frame

/-! Publishing the next guard edits just its tag and descriptor and
the live level. The original caller's stack, supply and request survive.
A descent from level three also leaves the base guard inactive. -/
namespace M0.Runtime.Kspace.Table.Boot.DescriptorMap.Descend
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open Linear Linear.Fill DirectMap
open Cursor.New
open Cursor.Dfs.Start (Depth)
open Report (Word)
open PadIntegral (Read)
open DirectMap.Resume (Step)

set_option maxHeartbeats 3000000
set_option maxRecDepth 65536

variable {b : BootConfig} {s t u v w z : State} {a word child parent root : PAddr}
    {img : Image} {r : FreeRAM} {x : BitVec 32} {real : BootImage} {i d : Nat}
    {g : Pack.Guard} {inv : Cached.Inventory} {l : Depth} {step : Step}
    {m n : Memory} {job : Aim} {extra : Nat}

theorem layout (step : Step) : Resume.Layout origin step := by
  constructor <;> cases step <;> decide +kernel

theorem Stable.after {ptr : PAddr} (h : Stable b t z.mem job)
    (post : Resume.Post z u origin ptr step) : Stable b t u.mem job := by
  obtain ⟨_,level,pair⟩ := post.writes
  have lo : (physical origin).toNat ≤ (physical (origin + step.offset)).toNat :=
    by cases step <;> decide +kernel
  have hi : (physical (origin + step.offset)).toNat + 16 ≤ (physical origin).toNat + 32 :=
    by cases step <;> decide +kernel
  apply h.transfer
  intro q k val old area
  obtain ⟨_,left,right⟩ := area
  exact pair.keep (level.keep old (by unfold apart; omega)) (by unfold apart; omega)

theorem Gap.afterThird {ptr : PAddr} (h : Gap z.mem .second)
    (post : Resume.Post z u origin ptr .third) : Gap u.mem .second := by
  obtain ⟨_,level,pair⟩ := post.writes
  obtain ⟨w,payload⟩ := h.stale
  exact ⟨⟨h.empty.1,pair.keep (level.keep h.empty.2 (.inr (by decide +kernel)))
    (.inr (by decide +kernel))⟩,w,payload.1,pair.keep (level.keep payload.2
      (.inr (by decide +kernel))) (.inr (by decide +kernel))⟩

open DirectMap.Drop (tag)

theorem offPair (i : Nat) (hi : i < 4) (ne : i ≠ (nextGuard step).index) :
    apart (physical (origin + 104)) 1 (physical (tag cursorDepth i)) 8 ∧
    apart (physical (origin + step.offset)) 16 (physical (tag cursorDepth i)) 8 ∧
    apart (physical (origin + 104)) 1 (physical (tag cursorDepth i + 8)) 8 ∧
    apart (physical (origin + step.offset)) 16 (physical (tag cursorDepth i + 8)) 8 := by
  rcases slotCases hi with rfl|rfl|rfl|rfl <;> cases step <;> first | exact (ne rfl).elim | decide +kernel

theorem pushed {ptr : PAddr} (p : Plan b) (h : Pending b t z root step job) (stable : Stable b t u.mem job)
    (post : Resume.Post z u origin ptr step) :
    Anchor b u.mem root := by
  obtain ⟨_,level,pair⟩ := post.writes
  have anchor := h.anchor
  have view := anchor.view
  have high := h.below
  refine ⟨⟨?_,anchor.original.mapped⟩,
    updateView view ?_ ?_ stable.range.position stable.range.stop ?_⟩
  · exact (anchor.original.held.keep p level (by decide +kernel)).keep
      p pair (by cases step <;> decide +kernel)
  · intro i hi v old
    by_cases eq : i = (nextGuard step).index
    · subst i
      exact ⟨1,by cases step <;> exact post.active,fun ge => False.elim (by omega)⟩
    have sep := offPair i hi eq
    exact ⟨v,⟨old.1,pair.keep (level.keep old.2 sep.1) sep.2.1⟩,fun _ => rfl⟩
  · have sep := (offPair _ (guard b).bound (Nat.ne_of_gt high)).2.2
    exact ⟨view.descriptor.1,pair.keep (level.keep view.descriptor.2 sep.1) sep.2⟩
  · exact ⟨view.current.1,pair.keep (level.keep view.current.2 (.inl (by decide +kernel)))
      (.inl (by cases step <;> decide +kernel))⟩

theorem Call.left (h : Call img b t v root a child word inv step job extra) :
    extra ≤ (Attach.spent inv).pending.length := by
  rw [Attach.spent,Cached.spend_pending,List.length_drop]
  have enough := h.enough
  omega

theorem Call.finished (h : Call img b t v root a child word inv step job extra) (p : Plan b)
    (out : Attach.Attached img b v z a child word (depth step) inv job.count)
    (post : Resume.Post z u origin (Slot.va (Attach.fresh inv) 0) step) :
    Finished img b t u root a child word inv step job extra := by
  have pending := h.returned out
  have stable := pending.stable.after post
  obtain ⟨_,level,pair⟩ := post.writes
  have supply := out.supply (g := nextGuard step) (by cases step <;> rfl)
    h.left
  have now := (supply.stack p level (by decide +kernel)).stack p pair
    (by cases step <;> decide +kernel) (by cases step <;> decide +kernel)
  refine ⟨pending.regs.copy ?_,stable,now,?_,?_,?_,
    (post.keeps 2 (by decide)).trans out.stack,fun hit => pair.has (level.has (out.space hit)),?_,
    pushed p pending stable post,⟨?_,h.ready.mapped⟩,h.separate.2,pending.below⟩
  · intro k hit
    have safe : ∀ k ∈ tracked, k ∉ [10,11,12,13] := by decide +kernel
    exact post.keeps k (safe k hit)
  · have off : step.offset = Check.slotOffset (target step) := by cases step <;> rfl
    have active := post.active
    have ptr := post.ptr
    rw [off] at active ptr
    exact ⟨active,ptr,stable.start⟩
  · rw [show (target step).level = step.next.truncate 8 by cases step <;> rfl]
    exact post.level
  · rw [show (target step).tag = step.next by cases step <;> rfl]
    exact post.current
  · intro eq
    subst step
    exact (pending.lower rfl).afterThird post
  exact (out.parent.keep p level (by decide +kernel)).keep p pair (by cases step <;> decide +kernel)

theorem Finished.next (h : Finished img b t u root a child word inv .third) :
    Source img b t u root a (Attach.fresh inv) word (nextGuard .third) (Attach.spent inv) .second :=
  ⟨⟨h.regs,h.stable,h.level,h.lower rfl,by intro eq; contradiction,
    h.anchor,Nat.lt_trans (by decide +kernel) h.below⟩,
    h.supply,rfl,h.away⟩

theorem Finished.vacant (h : Finished img b t u root a child word inv .third) (want : width b = .base) :
    Walk.Vacant b u (Attach.fresh inv) .second (descriptorStart b) := by
  have frame := h.supply.held.frame
  exact ⟨⟨h.regs.test.cursor,h.current,by rw [h.regs.test.level]; change (width b).tag ≤ _; rw [want]; decide +kernel,
    h.regs.test.bias,h.regs.max,h.guard,frame.aligned,slotIndex _ _,slotBound _ _⟩,
    h.stack,frame,h.supply.held.level,h.supply.mapped,h.space⟩

end M0.Runtime.Kspace.Table.Boot.DescriptorMap.Descend
