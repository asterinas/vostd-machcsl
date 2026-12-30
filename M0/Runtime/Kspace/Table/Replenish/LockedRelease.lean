import M0.Runtime.Kspace.Table.Replenish.LockedBalance
import M0.Runtime.Kspace.Cache.Refill.Resume.Spec

/-! Preserve the allocator's return values and stack spills across
the release fence, low-byte unlock and publication of the byte count. -/
namespace M0.Runtime.Kspace.Table.Replenish.Locked
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)
open Pool Pool.Transfer
open Pool.Transfer.Pools (View)
open Cache.Refill (poolSP)
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000

variable {img : Image} {b : BootConfig} {s t u v w : State} {root old : PAddr}
    {d : Nat} {y : View} {r q : RegMap}

abbrev Resume (s v : State) (r : RegMap) (d : Nat) (old : PAddr) (y : View) :=
  Cache.Refill.Resume.Ready s v r d old (Serve.block y.g 3) (decide (Serve.granted y.g 3))

abbrev Released (u v : State) (y : View) := Release.Post u v Buddy.base (Serve.amount y.g 3)

theorem suspended (h : Prior img b s t root d old y r q)
    (mem : MemoryPost t w d y) (step : Balanced w u y d b.harts) (drop : Released u v y) :
    Cache.Refill.Suspended s.regs r d v.mem := by
  have keep {a k x} (word : Word w.mem a k x)
      (size : apart buddySizePA 8 a k := by decide +kernel)
      (lock : apart buddyLockPA 1 a k := by decide +kernel) : Word v.mem a k x :=
    drop.keep (by rw [step.mem]; exact word) size lock
  refine h.saved.toSuspended.transfer h.input.ready.room ?_
    (keep (mem.keep h.saved.held)) (keep (mem.keep h.saved.cache))
  intro a k x word lo hi
  exact keep (mem.stack word lo hi)
    (.inr (Nat.le_trans hi (by decide +kernel))) (.inr (Nat.le_trans hi (by decide +kernel)))

theorem resume (h : Prior img b s t root d old y r q) (f : Fallback b t w d y q)
    (step : Balanced w u y d b.harts) (drop : Released u v y) : Resume s v r d old y := by
  have reg := registers h f
  have mem := memory h f
  have keep (i : BitVec 5) (hi : i ∈ [2,3,19,20,21,23,24,25,26,27] := by decide) :
      v.regs.get i = w.regs.get i := by
    have allowed : i ∉ [10,11,12] ∧ i ∉ [5,6,10,11,12,13,14,15,16,17] := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with e|e|e|e|e|e|e|e|e|e <;> subst i <;> decide
    exact (drop.keeps i allowed.1).trans (step.keeps i allowed.2)
  refine ⟨h.caller,suspended h mem step drop,h.input.ready.room,h.input.ready.stack,
    (keep 2).trans reg.sp,(keep 3).trans reg.gp,(keep 21).trans reg.pool,?_,
    fun yes => (keep 20).trans (reg.payload (of_decide_eq_true yes)),?_,
    drop.keep (by rw [step.mem]; exact mem.keep h.post.held.empty),
    drop.keep (by rw [step.mem]; exact mem.keep h.post.held.cpu),
    drop.keep (by rw [step.mem]; exact mem.keep h.post.held.count),?_⟩
  · simpa only [decide_eq_true_eq] using (keep 19).trans reg.tag
  · intro i hi
    exact (keep i (List.mem_append_right [2,3,19,20,21] hi)).trans (reg.upper i hi)
  intro _ i
  obtain ⟨_,publish,release⟩ := drop.writes
  apply release.has
  apply publish.has
  rw [step.mem]
  exact mem.shape.has (h.slots i)

theorem releasePath [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (image : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K) (p : Plan b) (h : Prior img b s t root d old y r q)
    (f : Fallback b t w d y q) (step : Balanced w u y d b.harts)
    (full : Whole buddyLockPA 4 u.mem) :
    ∃ v, Binary.path phys K cpu cfg Release.entry (u.own cpu) Release.rows Pool.Return.entry (v.own cpu) ∧
      Released u v y ∧ Resume s v r d old y := by
  obtain ⟨v,exec,drop⟩ := Release.run (step.release p h f) full
  exact ⟨v,Early.run_pathWith image cpu cfg hc access _ _ _ _ _ exec,drop,resume h f step drop⟩

end M0.Runtime.Kspace.Table.Replenish.Locked
