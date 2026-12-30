import M0.Runtime.Kspace.Table.Cursor.Dfs.Root.Away

/-! At a loop point, the mask, return frame and parent metadata
remain readable. Before locking a sibling, its own initially free
lock word is still available with all high bytes intact. -/
namespace M0.Runtime.Kspace.Table.Cursor.Dfs.Root
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)
open Replenish.Cycle (Output RootPage)
open Start (Slice)

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

variable {b : BootConfig} {a z q : PAddr} {pool : FreeRAM} {out : Output}
    {page : RootPage b a pool out} {r : Slice} {d i n : Nat}
    {s t u v w : State} {j k : Fin 256} {m m' : Memory}

theorem closeSlot (p : Plan b) (f : Slot.Frame b z) (o : Nat) (small : o < 8) :
    (Slot.pa b z 0 + BitVec.ofNat 64 o).toNat = (Slot.pa b z 0).toNat + o :=
  Slot.fieldNat (f.paAligned p 0 (by decide)) small

namespace Trace

variable (p : Plan b) (h : Ready s u d r page) (old : Trace u.mem m d r page i)
include p h old

theorem saved : Callee.Frame.Saved Start.bytes (Start.sp d) s.regs m := by
  intro c hit
  have prev := h.post.saved c hit
  refine ⟨prev.1,old.keep prev.2 ?_⟩
  intro j _
  have ⟨_,lo,hi⟩ := h.start.room
  have top := h.start.room.top
  have bounds := of_decide_eq_true (List.all_eq_true.mp h.start.room.layout.bounds _
    (List.mem_map.mpr ⟨c,hit,rfl⟩))
  obtain ⟨_,_⟩ := bounds
  apply Away.stack p h <;> omega

theorem mask :
    PadIntegral.Read imageBank m (Start.sp d + 8) 8 Start.ppnMask := by
  refine ⟨h.post.mask.1,old.keep h.post.mask.2 ?_⟩
  intro j _
  have off : (physical (Start.sp d + 8)).toNat =
      initStackPA.toNat + (d-128+8) := (h.start.room.slot 8).2
  have := h.start.room.upper
  have := h.depth
  apply Away.stack p h <;> omega

theorem level : Word m (Slot.pa b a 0 + 3) 1 r.depth.level := by
  refine old.keep h.post.level ?_
  intro j _
  have notRoot := (page.pages.page _ (page.member j)).1.1
  apply Away.other p h h.start.frame notRoot <;>
    erw [closeSlot p h.start.frame 3 (by decide)] <;> omega

theorem nextWord {x : BitVec (8*n)} (fresh : i ≤ slot j)
    (word : Word u.mem q n x)
    (lo : (Slot.pa b (page.child j) 0).toNat ≤ q.toNat)
    (hi : q.toNat + n ≤ (Slot.pa b (page.child j) 0).toNat + 8) : Word m q n x := by
  apply old.keep word
  intro k hk
  refine Away.other p h (frame page j) ?_ lo hi
  intro eq
  have same := page.unique eq
  subst k
  exact Nat.not_le_of_lt hk.2 fresh

theorem nextNode (fresh : i ≤ slot j) : Cursor.Node b m (page.child j) 3 := by
  obtain ⟨f,stray,rank,x,word,clear⟩ := h.nodes j
  refine ⟨f,old.nextWord p h fresh stray ?_ ?_,old.nextWord p h fresh rank ?_ ?_,
    x,old.nextWord p h fresh word ?_ ?_,clear⟩ <;>
    first | (erw [closeSlot p f 2 (by decide)] <;> omega)
          | (erw [closeSlot p f 3 (by decide)] <;> omega)
          | (erw [closeSlot p f 4 (by decide)] <;> omega)

theorem origin {x : BitVec 32} (fresh : i ≤ slot j)
    (lock : Word m (field b (page.child j)) 4 x) :
    Word u.mem (field b (page.child j)) 4 x := by
  obtain ⟨y,was,_⟩ := (h.nodes j).unlocked
  have prior := old.nextWord p h fresh was (by erw [closeSlot p (frame page j) 4 (by decide)]; omega)
    (by erw [closeSlot p (frame page j) 4 (by decide)])
  have eq : y = x := congrArg Prod.fst (Option.some.inj (prior.symm.trans lock))
  exact eq ▸ was

end Trace

end M0.Runtime.Kspace.Table.Cursor.Dfs.Root
