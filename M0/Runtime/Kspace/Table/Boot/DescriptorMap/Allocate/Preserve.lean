import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Allocate.Claim
import M0.Runtime.Kspace.Table.Cursor.New.Pack.Client

/-! The allocation callback only replaces the copied PTE in the caller's
entry. The cursor arguments, parent guard, and saved registers survive. -/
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
    {img : Image} {x : BitVec 32} {l : BitVec 8} {rank : PAddr} {i d : Nat} {xs : List PAddr}

theorem locals (layout : Cursor.New.Layout d) (deep : 384 ≤ d)
    (prior : Cursor.New.FrameArgs c.mem d source hi)
    (back : CallbackReturnAt c y fresh (Cursor.Child.depth d) (arg d)) :
    Cursor.New.FrameArgs y.mem d source hi := by
  have upper := layout.room.upper
  have first := (site layout deep).layout.first
  have pos := argAt layout
  have base := layout.base
  change (physical (Cursor.New.sp d)).toNat + 240 = initStackPA.toNat + d at base
  apply Cursor.New.Pack.copyLocals prior
  intro j al bound v old
  have off := (layout.slot j al (by omega)).2
  exact back.keepAt old (by rw [top deep]; omega) (by omega) (.inr (by omega))

theorem saved {r} (pre : Request b s u a l rank d source hi i)
    (sent : Cursor.Child.SentAt b s c a l rank d source hi i) (p : Plan b)
    (deep : 384 ≤ d) (back : CallbackReturnAt c y fresh (Cursor.Child.depth d) (arg d))
    (prior : Callee.Frame.Saved Cursor.New.sizeBytes (Cursor.New.sp d) r s.mem) :
    Callee.Frame.Saved Cursor.New.sizeBytes (Cursor.New.sp d) r y.mem := by
  have layout := pre.layout
  have upper := layout.room.upper
  have first := (site layout deep).layout.first
  have pos := argAt layout
  have guard := refAt layout
  have high := Cursor.Lock.high p pre.frame
  have base := layout.base
  change (physical (Cursor.New.sp d)).toNat + 240 = initStackPA.toNat + d at base
  obtain ⟨m,_,lock,save,record⟩ := sent.edits
  apply Cursor.New.Pack.copySaved layout prior
  intro q value old low hi
  have live : Word m q 8 value := by
    rcases lock with rfl|edit
    · exact old
    exact edit.keep old (.inr (by omega))
  have after := record.keep (save.keep live (.inl (by omega))) (.inl (by omega))
  exact back.keepAt after (by rw [top deep]; omega) (by omega) (.inl (by omega))

variable {sp ref : PAddr} {n : BitVec 16}

theorem idleKept (h : Invocation img b owner c a fresh old word l n d sp ref i xs) (p : Plan b)
    (prepared : Prepared img b c t a fresh old l n d sp ref i xs)
    (store : AllocEntry.Install.PostAt b t y a sp ref (Encode.encoded fresh 0) n) :
    KeepsIdle b c.mem y.mem a fresh := by
  intro addr ne diff idle
  have high : (physical (sp + 8)).toNat + 8 ≤ initStackPA.toNat + initStackSize := by
    rw [h.site.layout.first]
    have := h.low
    have := h.high
    omega
  obtain ⟨v,hit,packed⟩ := prepared.trace
  have old := idle.below p (h.call.room.writes c)
    (Nat.le_trans h.call.room.endBound Cursor.Dfs.Root.stackBelow)
  have keep := callbackKeepAt p h.site.lower hit packed idle.frame diff
  have restored : IdleChild b t.mem addr := by
    apply old.transfer p
    intro q k val prev lo hi
    exact keep.keep prev (.inr (.inl ⟨lo,by omega⟩))
  obtain ⟨_,copy,inc⟩ := store.writes
  exact (restored.below p copy (Nat.le_trans high Cursor.Dfs.Root.stackBelow)).descriptor p
    h.call.frame (Ne.symm ne) inc (Nat.le_refl _) (by omega)

theorem inheritedAt (p : Plan b) (pre : Request b s u a l rank d source hi i)
    (sent : Cursor.Child.SentAt b s c a l rank d source hi i) (deep : 384 ≤ d)
    (back : CallbackReturnAt c y fresh (Cursor.Child.depth d) (arg d))
    (post : KeepsIdle b c.mem y.mem a fresh) : Preserved b s.mem y.mem a fresh d := by
  obtain ⟨m,_,lock,save,record⟩ := sent.edits
  have layout := pre.layout
  have upper := layout.room.upper
  have pos := Cursor.Lock.fieldAt p pre.frame
  have high := Cursor.Lock.high p pre.frame
  have base := layout.base
  change (physical (Cursor.New.sp d)).toNat + 240 = initStackPA.toNat + d at base
  have first := (site layout deep).layout.first
  have argPos := argAt layout
  have refPos := refAt layout
  constructor
  · intro q k val prior lo hi
    have after : Word m q k val := by
      rcases lock with rfl | edit
      · exact prior
      exact edit.keep prior (.inr (by omega))
    have copied := record.keep (save.keep after (.inl (by omega))) (.inl (by omega))
    exact back.keepAt copied (by rw [top deep]; omega) hi (.inl (by omega))
  intro addr ne diff idle
  have retained : IdleChild b m addr := by
    rcases lock with rfl | edit
    · exact idle
    exact idle.descriptor p pre.frame (Ne.symm ne) edit (by omega) (by omega)
  have low := Cursor.Dfs.Root.stackBelow
  exact post ne diff ((retained.below p save (by omega)).below p record (by omega))

theorem retained (h : Invocation img b owner c a fresh old word l n d sp ref i xs) (p : Plan b)
    (prepared : Prepared img b c t a fresh old l n d sp ref i xs)
    (store : AllocEntry.Install.PostAt b t y a sp ref (Encode.encoded fresh 0) n) :
    KeepsLocks b c.mem y.mem fresh ∧
    ClaimedChild b y.mem fresh l ∧
    Stock img b y.mem xs (old-4096) word owner := by
  have high : (physical (sp + 8)).toNat + 8 ≤ initStackPA.toNat + initStackSize := by
    rw [h.site.layout.first]
    have := h.low
    have := h.high
    omega
  have stock := h.stock.stack p (h.call.room.writes c) h.call.room.endBound
  obtain ⟨v,hit,packed⟩ := prepared.trace
  refine ⟨?_,cacheContents p h.site.lower hit packed store stock.constants stock.isa stock.guardWord stock.slotRef h.call.frame
    h.toInputs.distinct (fun mem => h.away (List.mem_append_left _ mem)) h.spent
    high⟩
  intro addr level diff lock
  have prior := lock.keep p (h.call.room.writes c) h.call.room.endBound
  have keep := callbackKeepAt p h.site.lower hit packed lock.frame diff
  have current : Cursor.Lock.HeldAt b t.mem addr level := by
    apply prior.transfer p
    intro q k val old lo hi
    exact keep.keep old (.inr (.inl ⟨lo,by omega⟩))
  obtain ⟨_,copy,inc⟩ := store.writes
  have saved := current.keep p copy high
  by_cases same : a = addr
  · subst addr
    exact DirectMap.PTE.Count.keepLockAt p saved inc
  have gap := AllocEntry.Success.slotsApart p saved.frame h.call.frame same
  apply saved.transfer p
  intro q k val old lo hi
  exact inc.keep old (by unfold apart at gap ⊢; omega)

end M0.Runtime.Kspace.Table.Boot.DescriptorMap.Allocate
