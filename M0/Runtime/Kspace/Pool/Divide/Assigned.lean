import M0.Runtime.Kspace.Pool.Divide.AttachPath
import M0.Runtime.Kspace.Pool.Divide.Place

/-! Track the exact memory after reserving a previously absent ID
or reusing the current one. Only the source and list label may
have changed at this point. -/
namespace M0.Runtime.Kspace.Pool.Divide.Identity
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open Insertion (field)
open Split (copyOwned)
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 1600000

structure Header (base : PAddr) (m : Memory) (i : Nat) (id : PAddr) : Prop where
  head : Word m (field base i 0) 8 0
  tail : Word m (field base i 8) 8 0
  length : Word m (field base i 16) 8 0
  label : Word m (field base i 24) 8 id

structure Assigned (base : PAddr) (b : BootConfig) (m : Memory) (x : PAddr) (i : Nat)
    (old source : PAddr) : Prop where
  header : Header base (assign base i old source m) i (identity old source)
  owned : Enlist.Owned b (assign base i old source m) x i
  count : Word (assign base i old source m) ListId.counter 8 (successor old source)
  trace : ∃ n, Writes m n ListId.counter 8 ∧ Writes n (assign base i old source m) (field base i 24) 8

variable {base : PAddr} {cap : Nat} {b : BootConfig} {s : State} {m : Memory} {x old source : PAddr} {req i : Nat}

theorem assigned (l : Place b x i base cap) (empty : Header base m i old)
    (owned : Enlist.Owned b m x i) (count : Word m ListId.counter 8 source) :
    Assigned base b m x i old source := by
  by_cases fresh : old = 0
  · have step := Writes.store m ListId.counter 8 (source+1)
    have write := Writes.store (put ListId.counter 8 (source+1) m) (field base i 24) 8 source
    have keep {off : PAddr} (ok : off ∈ [0,8,16,24]) (away : apart 24 8 off 8)
        (w : Word m (field base i off) 8 0) :
        Word (assign base i old source m) (field base i off) 8 0 := by
      rw [assign,ite_eq_left fresh]
      exact write.keep (step.keep w (Or.symm (l.table.counterField l.valid off ok))) (l.table.pair l.valid 24 off (by decide) ok away)
    refine ⟨⟨keep (by decide) (by decide) empty.head,keep (by decide) (by decide) empty.tail,
      keep (by decide) (by decide) empty.length,?_⟩,copyOwned ?_ owned,?_,?_⟩
    · rw [assign,identity,ite_eq_left fresh,ite_eq_left fresh]
      exact same (step.has ⟨_,empty.label⟩) source
    · intro j y w hj
      rw [assign,ite_eq_left fresh]
      have before := l.before 24 j (by decide) hj
      exact write.keep (step.keep w (.inl (l.counter j hj))) (.inl before)
    · rw [assign,successor,ite_eq_left fresh,ite_eq_left fresh]
      exact write.keep (same ⟨_,count⟩ _) (l.table.counterField l.valid 24)
    rw [assign,ite_eq_left fresh]
    exact ⟨_,step,write⟩
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [assign,identity,fresh,ite_false] using empty
  · simpa only [assign,fresh,ite_false] using owned
  · simpa only [assign,successor,fresh,ite_false] using count
  rw [assign,ite_eq_right fresh]
  exact ⟨_,.refl _ _ _,.refl _ _ _⟩

theorem attach (l : Place b x i base cap) (h : Ready b s x i old source base cap)
    (state : Assigned base b s.mem x i old source) (current : s.regs.get 18 = BitVec.ofNat 64 (i+1))
    (requested : s.regs.get 9 = BitVec.ofNat 64 req) (le : req ≤ i) :
    Attach.Ready b (result base b s x i old source) x req i base cap := by
  have stamp := Shape.put (assign base i old source s.mem) (Slot.pa b x 7) 8 (identity old source)
  exact ⟨h.list,h.cursor,rfl,rfl,rfl,current,requested,
    other state.header.head (.inr (l.before 0 7)) _,
    other state.header.tail (.inr (l.before 8 7)) _,
    other state.header.length (.inr (l.before 16 7)) _,
    stamp.has ⟨_,state.owned.first⟩,stamp.has ⟨_,state.owned.second⟩,h.table,h.small,le⟩

end M0.Runtime.Kspace.Pool.Divide.Identity
