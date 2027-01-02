import M0.Runtime.Kspace.Table.Boot.Linear.Fill.ChildLookup

/-! The descriptor cursor can use the next two cache hits without
assuming a new allocation oracle. Each hit removes its own frame,
and no remaining frame aliases the selected descriptor table. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear.Fill
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap

set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {b : BootConfig} {s t z w v y : State} {a word : PAddr}
    {img : Image} {r : FreeRAM}

variable {u : State} {x : BitVec 32}

theorem wholeStock (entry : Reached img b s t r a x word) (call : ReadyNext b t z a word)
    (p : Plan b) (cov : Descriptor.covered b) (small : Cursor.wide b.limit = false)
    (whole : b.limit.toNat % 2^30 = 0) : Remaining img b z.mem r a word := by
  obtain ⟨_,first⟩ := entry.first
  obtain ⟨away,_⟩ := (first.install small).1.localPages p cov small
  have prior : Stock img b t.mem (result b r a).cache.pending.reverse
      (result b r a).cache.count word a :=
    ⟨entry.localPages p cov small,entry.live.constants (entry.constants p cov small),
      entry.live.isa,entry.live.guardWord,entry.live.slotRef⟩
  obtain ⟨_,out,post⟩ := call.trace
  obtain ⟨_,returned,test⟩ := out.trace
  obtain ⟨_,drop,_,back⟩ := returned.trace
  obtain ⟨_,push,unlock⟩ := back.writes
  have pos := Unlock.flag_nat out.frame p
  have before := (prior.stack p drop.writes (by decide +kernel)).stack p push (by decide +kernel)
  have kept := before.descriptor p out.frame away unlock (by omega) (by omega)
  rw [← test.mem] at kept
  rw [Remaining,wholeReserve r a whole]
  exact kept.stack p post.writes (by decide +kernel)

theorem Complete.stock (h : Complete img b s z r a x word) (p : Plan b)
    (cov : Descriptor.covered b) (small : Cursor.wide b.limit = false) :
    Remaining img b z.mem r a word := by
  obtain ⟨_,out,finish⟩ := h.trace
  by_cases whole : b.limit.toNat % 2^30 = 0
  · rw [ite_eq_left whole] at finish
    subst z
    obtain ⟨_,_,entry,call⟩ := out.aligned whole
    exact wholeStock entry call p cov small whole
  rw [ite_eq_right whole] at finish
  obtain ⟨_,_,done⟩ := out.complete whole
  obtain ⟨_,prior,_⟩ := out.trace
  obtain ⟨_,_,entry,_⟩ := prior.partialPage whole
  exact finish.retains (reserveAway entry p cov small whole) (done.resources p cov entry whole).1

theorem Selected.stock (h : Selected img b s z r a x word) (p : Plan b)
    (cov : Descriptor.covered b) (small : Cursor.wide b.limit = false) :
    Stock img b z.mem (reserve b r a).pending.reverse (reserve b r a).count word a := by
  obtain ⟨t,_,⟨_,done,lookup⟩,_,_,_,rfl⟩ := h.trace
  exact (done.stock p cov small).stack p lookup.writes (by decide +kernel)

theorem Selected.away (h : Selected img b s z r a x word) (p : Plan b)
    (cov : Descriptor.covered b) (small : Cursor.wide b.limit = false) :
    z.regs.get 9 ∉ (reserve b r a).pending.reverse := by
  obtain ⟨t,child,seen,idx,diff,_,rfl⟩ := h.trace
  have hit := List.mem_reverse.mp (List.mem_of_getElem? idx)
  have absent := (seen.siblings p cov small child hit diff).1
  exact fun mem => absent (reserveSubset (List.mem_reverse.mp mem))

theorem Selected.usable (h : Selected img b s z r a x word)
    (small : Cursor.wide b.limit = false) : Cached.Usable b a (reserve b r a) := by
  obtain ⟨_,final⟩ := h.mapping
  obtain ⟨_,advanced,_⟩ := final.trace
  obtain ⟨_,entry,_⟩ := advanced.trace
  exact (entry.usable small).spend (consumed b)

structure Pair (b : BootConfig) (r : FreeRAM) (a active first second : PAddr)
    (xs : List PAddr) : Prop where
  order : (reserve b r a).pending = first :: second :: xs
  one : Cached.Fresh b a (unspent b r a) first
  two : Cached.Fresh b a ((unspent b r a).takeRange first 4096) second
  separate : apart first 4096 second 4096
  firstAway : first ≠ active
  secondAway : second ≠ active
  firstSpent : first ∉ (second :: xs).reverse
  secondSpent : second ∉ xs.reverse
  activeAway : active ∉ xs.reverse

theorem reserveSize (b : BootConfig) (r : FreeRAM) (a : PAddr) :
    5 ≤ (reserve b r a).pending.length := by
  have len := remaining b r a
  unfold consumed at len
  split at len
  · omega
  split at len <;> omega

theorem Selected.nextPair (h : Selected img b s z r a x word) (p : Plan b)
    (cov : Descriptor.covered b) (small : Cursor.wide b.limit = false) :
    ∃ first second xs, Pair b r a (z.regs.get 9) first second xs := by
  have usable := h.usable small
  have apartList := usable.disjoint
  have away := h.away p cov small
  have enough := reserveSize b r a
  cases eq : (reserve b r a).pending with
  | nil => rw [eq] at enough; contradiction
  | cons first tail =>
    cases tail with
    | nil => simp [eq] at enough
    | cons second xs =>
      rw [eq] at apartList
      rw [List.mem_reverse,eq] at away
      obtain ⟨prior,rest⟩ := List.pairwise_cons.mp apartList
      have later := (List.pairwise_cons.mp rest).1
      have gap := prior second List.mem_cons_self
      have one := usable.fresh first (by rw [eq]; exact List.mem_cons_self)
      have two := usable.fresh second (by rw [eq]; exact List.mem_cons_of_mem _ List.mem_cons_self)
      rw [reservePool] at one two
      refine ⟨first,second,xs,eq,one,⟨two.1,two.2.1,two.2.2.after_range gap⟩,gap,
        fun same => away (same ▸ List.mem_cons_self),
        fun same => away (List.mem_cons_of_mem _ (same ▸ List.mem_cons_self)),?_,?_,?_⟩
      · intro bad
        have clash := prior _ (List.mem_reverse.mp bad)
        unfold apart at clash
        omega
      · intro bad
        have clash := later _ (List.mem_reverse.mp bad)
        unfold apart at clash
        omega
      exact fun bad => away (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_reverse.mp bad)))

end M0.Runtime.Kspace.Table.Boot.Linear.Fill
