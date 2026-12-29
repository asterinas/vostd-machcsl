import M0.Runtime.Metadata.Snapshot.Code
import M0.Runtime.Metadata.Track.Spec

/-! Each occupied range starts at the corresponding arena base and ends
at the actual cursor. Either range may be empty. Reading the allocator
does not move a cursor. -/
namespace M0.Runtime.Metadata.Snapshot
open MachCSL M0.Early Allocation Borrow
open FrameMeta (metaSP)
open Report (Word alloc)
open PadIntegral (Read)
open Iris Iris.BI

structure Ready (s : State) (a : Pools.Arena) (low high : PAddr) : Prop where
  allocator : s.regs.get 10 = KA.allocator
  one : s.regs.get 11 = 1
  sp : s.regs.get 2 = metaSP
  space : Walk.StackSpace s.mem
  fields : Fields a s.mem low 0 high metaFrame

structure SavedAt (p : PAddr) (m : Memory) (a : Pools.Arena) (low high : PAddr) : Prop where
  first : Read imageBank m p 8 a.lowBase
  cursor : Read imageBank m (p+8) 8 low
  second : Read imageBank m (p+16) 8 a.highBase
  last : Read imageBank m (p+24) 8 high

abbrev Saved := SavedAt (metaSP+56)

theorem SavedAt.keep {p : PAddr} {m t : Memory} {a : Pools.Arena} {low high q : PAddr}
    {k : Nat} (saved : SavedAt p m a low high) (w : Writes m t q k)
    (first : apart q k (physical p) 8 := by decide +kernel)
    (cursor : apart q k (physical (p+8)) 8 := by decide +kernel)
    (second : apart q k (physical (p+16)) 8 := by decide +kernel)
    (last : apart q k (physical (p+24)) 8 := by decide +kernel) :
    SavedAt p t a low high :=
  ⟨⟨saved.first.1,w.keep saved.first.2 first⟩,⟨saved.cursor.1,w.keep saved.cursor.2 cursor⟩,
   ⟨saved.second.1,w.keep saved.second.2 second⟩,⟨saved.last.1,w.keep saved.last.2 last⟩⟩

structure Post (s t : State) (a : Pools.Arena) (low high : PAddr) : Prop where
  sp : t.regs.get 2 = metaSP
  start : t.regs.get 24 = 0
  fresh : t.regs.get 11 = 0
  keeps : ∀ (k : BitVec 5), k ∉ [11,12,13,14,15,24] → t.regs.get k = s.regs.get k
  space : Walk.StackSpace t.mem
  saved : Saved t.mem a low high
  fields : Fields a t.mem low 0 high metaFrame
  trace : ∃ m u, Writes s.mem m alloc 4 ∧
    Writes m u (physical (metaSP+56)) 32 ∧ Writes u t.mem alloc 1

theorem Post.keep {s t : State} {a : Pools.Arena} {low high p : PAddr}
    {k : Nat} {v : BitVec (8*k)} (post : Post s t a low high) (old : Word s.mem p k v)
    (acq : apart alloc 4 p k := by decide +kernel)
    (spills : apart (physical (metaSP+56)) 32 p k := by decide +kernel)
    (rel : apart alloc 1 p k := by decide +kernel) : Word t.mem p k v := by
  obtain ⟨_,_,h,w,r⟩ := post.trace
  exact r.keep (w.keep (h.keep old acq) spills) rel

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (a : Pools.Arena) (low high : PAddr) : Binary.Contract GF where
  entry := entry
  exitPC := exitPC
  code := rows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post s t a low high⌝ ∗ t.own cpu

end M0.Runtime.Metadata.Snapshot
