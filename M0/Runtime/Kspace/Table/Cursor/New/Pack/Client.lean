import M0.Runtime.Kspace.Table.Cursor.New.Pack.Spec
import M0.Runtime.Kspace.Table.Cursor.Dfs.Restored

/-! The cursor's caller frame and scratch words lie above the
recursive walk. The descriptor spill ends at the first saved word. -/
namespace M0.Runtime.Kspace.Table.Cursor.New.Pack
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)
open PadIntegral (Read)
open Pool.Transfer

set_option maxRecDepth 32768
set_option maxHeartbeats 2200000

variable {b : BootConfig} {s t u : State} {a limit : PAddr} {d : Nat} {m m' : Memory}

variable {x : BitVec 32} {r : RegMap} {source lo hi baseVA : PAddr} {g : Guard}

theorem copyLocals (h : FrameArgs m d source hi)
    (keep : ∀ (i : Nat), i % 8 = 0 → i ≤ 56 → ∀ {v},
      Word m (physical (sp d + BitVec.ofNat 64 i)) 8 v →
      Word m' (physical (sp d + BitVec.ofNat 64 i)) 8 v) : FrameArgs m' d source hi :=
  ⟨⟨h.output.1,keep 8 (by decide) (by decide) h.output.2⟩,
   ⟨h.ending.1,keep 16 (by decide) (by decide) h.ending.2⟩,
   ⟨h.bias.1,keep 24 (by decide) (by decide) h.bias.2⟩,
   ⟨h.offset.1,keep 32 (by decide) (by decide) h.offset.2⟩,
   ⟨h.mask.1,keep 40 (by decide) (by decide) h.mask.2⟩,
   ⟨h.token.1,keep 48 (by decide) (by decide) h.token.2⟩,
   ⟨h.location.1,keep 56 (by decide) (by decide) h.location.2⟩⟩

theorem copySaved (layout : Layout d)
    (saved : Callee.Frame.Saved sizeBytes (sp d) r m)
    (keep : ∀ {q v}, Word m q 8 v → initStackPA.toNat + (d-240+136) ≤ q.toNat →
      q.toNat + 8 ≤ initStackPA.toNat + d → Word m' q 8 v) :
    Callee.Frame.Saved sizeBytes (sp d) r m' := by
  intro c hit
  have word := saved c hit
  have first : (Callee.Frame.first sizeBytes (sp d)).toNat = initStackPA.toNat +
      (d-240+136) := layout.saved.start
  have endAt := layout.top
  have ⟨lo,hi⟩ := of_decide_eq_true (List.all_eq_true.mp layout.frame.bounds _
    (List.mem_map_of_mem hit))
  exact ⟨word.1,keep word.2 (by omega) (by omega)⟩

theorem fromRestored (layout : Layout d) (stack : u.regs.get 2 = sp d)
    (level : u.regs.get 8 = g.level) (descriptor : u.regs.get 22 = Slot.va a 0)
    (locals : FrameArgs u.mem d source hi) (restored : Dfs.Restored u t (d-240)) :
    ReadyAt t a d source hi g := by
  refine ⟨layout,(restored.regs 2 (by decide)).trans stack,
    (restored.regs 8 (by decide)).trans level,(restored.regs 22 (by decide)).trans descriptor,
    copyLocals locals ?_,restored.space⟩
  intro i al bound v word
  have off := (layout.slot i al (by omega)).2
  have := layout.room.upper
  exact restored.keep word (by omega) (by omega)

theorem fromDfsAt (layout : Layout d)
    (lock : Cursor.Lock.PostAt b s u a limit x d source lo hi baseVA)
    (restored : Dfs.Restored u t (d-240)) :
    ReadyAt t a d source hi (directGuard limit) :=
  fromRestored layout lock.stack lock.level lock.descriptor lock.locals restored

theorem fromDfs (layout : Layout d) (lock : Cursor.Lock.Post b s u a limit x d)
    (restored : Dfs.Restored u t (d-240)) : Ready t a limit d :=
  fromDfsAt layout lock restored

theorem savedAfterDfs (p : Plan b) (h : Cursor.Lock.ReadyAt b s a limit x d source lo hi)
    (lock : Cursor.Lock.PostAt b s u a limit x d source lo hi baseVA) (restored : Dfs.Restored u t (d-240))
    (saved : Callee.Frame.Saved sizeBytes (sp d) r s.mem) :
    Callee.Frame.Saved sizeBytes (sp d) r t.mem := by
  obtain ⟨m,acquire,spill⟩ := lock.edits
  apply copySaved h.layout saved
  intro q v word lo hi
  have above := Cursor.Lock.high p h.frame
  have off : (physical (sp d + 128)).toNat = initStackPA.toNat + (d-240+128) :=
    (h.layout.slot 128).2
  have := h.room.upper
  exact restored.keep (spill.keep (acquire.keep word (.inr (by omega))) (.inl (by omega)))
    (by omega) (by omega)

theorem PostAt.saved (post : PostAt s t a d source hi g) (layout : Layout d)
    (saved : Callee.Frame.Saved sizeBytes (sp d) r s.mem) :
    Callee.Frame.Saved sizeBytes (sp d) r t.mem := by
  apply copySaved layout saved
  intro q v word lo _
  have off : (physical (sp d + 64)).toNat = initStackPA.toNat + (d-240+64) :=
    (layout.slot 64).2
  exact post.writes.keep word (.inl (by omega))

end M0.Runtime.Kspace.Table.Cursor.New.Pack
