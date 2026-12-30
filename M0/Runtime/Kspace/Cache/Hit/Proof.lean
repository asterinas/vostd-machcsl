import M0.Runtime.Kspace.Cache.Hit.Pop

/-! The cache mutates only the borrow and count words. The common
accounting call mutates only the free-byte counter. In particular the
caller spills and all the page addresses survive the hit. -/
namespace M0.Runtime.Kspace.Cache.Hit
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

variable {r : RegMap} {s t u : State} {a old : PAddr} {i : Fin 12}

theorem keep {q n v} (word : Word s.mem q n v) (ok : apart Enter.borrowPA 8 q n ∧ apart Enter.countPA 8 q n) :
    Word (result s i a).mem q n v :=
  other (other (other word ok.1 _) ok.2 _) ok.1 _

theorem debit (h : Ready r s i a old) : Debit.Ready (result s i a) 4096 old := by
  refine ⟨h.primary,h.size,keep h.current ?_,keep h.counter ?_⟩
  all_goals decide +kernel

theorem protect {q n v} (debit : Debit.Post (result s i a) u 4096 old)
    (word : Word s.mem q n v) (ok : Outside q n) : Word u.mem q n v :=
  debit.writes.keep (keep word ⟨ok.1,ok.2.1⟩) ok.2.2

theorem restore (h : Ready r s i a old) (debit : Debit.Post (result s i a) u 4096 old) :
    Restore.Ready r u := by
  have stack : u.regs.get 2 = s.regs.get 2 := debit.keeps 2 (by decide)
  refine ⟨by rw [stack,h.stack],(debit.keeps 9 (by decide)).trans h.off,?_⟩
  rw [stack]
  intro x hx
  have saved := h.saved x hx
  exact ⟨saved.1,protect debit saved.2 (h.apart x hx)⟩

theorem post (h : Ready r s i a old) (debit : Debit.Post (result s i a) u 4096 old)
    (pop : Restore.Post r u t) : Post r s t i a old := by
  refine ⟨(pop.keeps 10 (by decide)).trans debit.tag,(pop.keeps 11 (by decide)).trans debit.payload,
    (pop.keeps 3 (by decide)).trans (debit.keeps 3 (by decide)),pop.regs,?_,?_,?_,?_,?_,?_⟩
  · have ok : ∀ k ∈ ([20,21,22,23,24,25,26,27] : List (BitVec 5)), k ∉ [1,2,8,9,18,19] ∧
        k ∉ [1,10,11,12,18,19] ∧ k ≠ 10 ∧ k ≠ 11 ∧ k ≠ 12 ∧ k ≠ 13 := by decide +kernel
    intro k hk
    obtain ⟨restored,saved,no10,no11,no12,no13⟩ := ok k hk
    refine (pop.keeps k restored).trans ((debit.keeps k saved).trans ?_)
    simp only [result,Cache.Borrow.released,selected,Cache.Borrow.acquired,RegMap.get,RegMap.set,
      ite_eq_right no10,ite_eq_right no11,ite_eq_right no12,ite_eq_right no13]
  all_goals rw [pop.mem]
  · exact debit.writes.keep (same ⟨_,held h⟩ 0) (by decide +kernel)
  · have count : Word (claimed s.mem) Enter.countPA 8 (length i) :=
      other h.count Enter.separate _
    have size : Word (popped s.mem i) Enter.countPA 8 (remaining i) :=
      same ⟨_,count⟩ _
    exact debit.writes.keep (other size Enter.separate _) (by decide +kernel)
  · exact debit.counter
  · have acquire := Writes.store s.mem Enter.borrowPA 8 (-1)
    have shrink := Writes.store (claimed s.mem) Enter.countPA 8 (remaining i)
    have release := Writes.store (popped s.mem i) Enter.borrowPA 8 0
    exact ((acquire.toShape.trans shrink.toShape).trans release.toShape).trans debit.writes.toShape
  exact fun word ok => protect debit word ok

end M0.Runtime.Kspace.Cache.Hit
