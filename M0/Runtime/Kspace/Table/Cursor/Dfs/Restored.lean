import M0.Runtime.Kspace.Table.Cursor.Dfs.Root.Link

/-! Both choices of starting level preserve the caller's stack
frame, CPU-local data and callee-saved registers. The root case
additionally retains the exact set of acquired locks in its trace. -/
namespace M0.Runtime.Kspace.Table.Cursor.Dfs
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Replenish.Cycle (Output RootPage)
open Report (Word)

set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

variable {b : BootConfig} {a q : PAddr} {pool : FreeRAM} {out : Output}
    {page : RootPage b a pool out} {r : Start.Slice} {d n : Nat}
    {s t u : State} {x : BitVec (8*n)}

structure Restored (s t : State) (d : Nat) : Prop extends Empty.Restored s t where
  space : Walk.StackSpace t.mem
  outside : ∀ {q n x}, Word s.mem q n x →
    (q.toNat+n ≤ initStackPA.toNat ∨ initStackPA.toNat+d ≤ q.toNat) →
    q.toNat+n ≤ Input.Tail.apPA.toNat → Word t.mem q n x

namespace Restored

theorem keep (h : Restored s t d) (word : Word s.mem q n x)
    (above : initStackPA.toNat + d ≤ q.toNat)
    (endAt : q.toNat + n ≤ initStackPA.toNat + initStackSize) : Word t.mem q n x :=
  h.outside word (.inr above) (Nat.le_trans endAt Root.stackBelow)

theorem push (h : Start.Ready b s a d r) (post : Start.Post b s u a d r)
    (word : Word s.mem q n x)
    (sep : q.toNat+n ≤ initStackPA.toNat ∨ initStackPA.toNat+d ≤ q.toNat) :
    Word u.mem q n x := by
  apply post.writes.keep word
  have top := h.room.beginAt
  have := h.room.lower
  unfold apart
  omega

theorem empty (h : Start.Ready b s a d r) (post : Start.Post b s u a d r)
    (done : Empty.Post s u t) : Restored s t d := by
  refine ⟨done.toRestored,by rw [done.mem]; exact post.space,?_⟩
  intro q n x word sep _
  rw [done.mem]
  exact push h post word sep

theorem root (p : Plan b) (h : Root.Ready s u d r page)
    (done : Root.Post s u t d r page) : Restored s t d := by
  refine ⟨done.toRestored,done.trace.space,?_⟩
  intro q n x word sep top
  apply done.trace.keep (push h.start h.post word sep)
  intro j _
  have off : (physical (Start.sp d + 16)).toNat =
      initStackPA.toNat + (d-128+16) := (h.start.room.slot 16).2
  have below := h.room.beginAt
  have lower := (Root.frame page j).afterDataAt p 0 (by decide)
  have := h.depth
  refine ⟨.inr ?_,?_,?_⟩
  · rw [Root.fieldNat p (Root.frame page j)]
    omega
  · unfold apart; omega
  · unfold apart; omega

end Restored
end M0.Runtime.Kspace.Table.Cursor.Dfs
