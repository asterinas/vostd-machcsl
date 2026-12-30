import M0.Runtime.Kspace.Cache.Complete.Spec

/-! Factor the conditional accounting call out of the cache and
epilogue proofs. A failed allocation touches only the borrow word. -/
namespace M0.Runtime.Kspace.Cache.Complete
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 2100000
variable {s t u v : State} {r : RegMap} {a old : PAddr} {hit : Bool}

theorem debit (h : Ready r s a old true) (cache : Batch.Post s u KA.frameCache a true) :
    Debit.Ready u 4096 old :=
  ⟨(cache.keeps 3 (by decide)).trans h.primary,(cache.keeps 8 (by decide)).trans h.size,
    cache.writes.keep h.current (by decide +kernel),cache.writes.keep h.count (by decide +kernel)⟩

structure Accounted (u v : State) (old : PAddr) (hit : Bool) : Prop where
  tag : v.regs.get 10 = u.regs.get 10
  payload : v.regs.get 11 = u.regs.get 11
  regs : ∀ i : BitVec 5, i ∉ [1,10,11,12,18,19] → v.regs.get i = u.regs.get i
  counter : Word v.mem Feed.counter 8 (if hit then old-4096 else old)
  writes : Writes u.mem v.mem Feed.counter 8
  same : hit = false → v = u

theorem charged (out : Debit.Post u v 4096 old) : Accounted u v old true :=
  ⟨out.tag,out.payload,out.keeps,out.counter,out.writes,by simp⟩

theorem skipped (h : Ready r s a old false) (out : Batch.Post s u KA.frameCache a false) :
    Accounted u u old false :=
  ⟨rfl,rfl,fun _ _ => rfl,out.writes.keep h.count (by decide +kernel),.refl ..,fun _ => rfl⟩

theorem restore (h : Ready r s a old hit) (cache : Batch.Post s u KA.frameCache a hit)
    (charge : Accounted u v old hit) : Restore.Ready r v := by
  have stack := (charge.regs 2 (by decide)).trans (cache.keeps 2 (by decide))
  refine ⟨by rw [stack,h.stack],(charge.regs 9 (by decide)).trans
    ((cache.keeps 9 (by decide)).trans h.off),?_⟩
  rw [stack]
  intro x hx
  have saved := h.saved x hx
  have apart := h.apart x hx
  exact ⟨saved.1,charge.writes.keep (cache.writes.keep saved.2 apart.1) apart.2⟩

theorem post (cache : Batch.Post s u KA.frameCache a hit) (charge : Accounted u v old hit)
    (pop : Restore.Post r v t) : Post r s t a old hit := by
  refine ⟨(pop.keeps 10 (by decide)).trans (charge.tag.trans cache.tag),
    (pop.keeps 11 (by decide)).trans (charge.payload.trans cache.payload),
    (pop.keeps 3 (by decide)).trans ((charge.regs 3 (by decide)).trans (cache.keeps 3 (by decide))),
    pop.regs,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have ok : ∀ i ∈ ([20,21,22,23,24,25,26,27] : List (BitVec 5)), i ∉ [1,2,8,9,18,19] ∧
        i ∉ [1,10,11,12,18,19] ∧ i ∉ [10,12,13,14,19] := by decide +kernel
    exact fun i hi => (pop.keeps i (ok i hi).1).trans
      ((charge.regs i (ok i hi).2.1).trans (cache.keeps i (ok i hi).2.2))
  all_goals rw [pop.mem]
  · exact charge.writes.keep cache.borrow (by decide +kernel)
  · exact charge.writes.keep cache.size (by decide +kernel)
  · have ok : ∀ i, apart Feed.counter 8 (physical (pageVA KA.frameCache i)) 8 := by decide +kernel
    exact fun yes i => charge.writes.keep (cache.slots yes i) (ok i)
  · exact charge.counter
  · exact cache.writes.toShape.trans charge.writes.toShape
  · exact fun word apart => charge.writes.keep (cache.writes.keep word apart.1) apart.2
  intro no
  rw [charge.same no]
  exact cache.unchanged no

end M0.Runtime.Kspace.Cache.Complete
