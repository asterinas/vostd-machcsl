import M0.Runtime.Metadata.Borrow.Captured.Live
import M0.Runtime.Metadata.Borrow.Descend.Link
import M0.Runtime.Metadata.Borrow.Install.Link
import M0.Runtime.Metadata.Borrow.Commit.Proof

/-! The reservation, allocation and child initialization cycle preserves
the loop arguments and advances exactly the cursor that was selected.
No claim about the contents of other PTEs is needed for this step. -/
namespace M0.Runtime.Metadata.Borrow.Captured
open MachCSL M0.Early Pools
open Allocation (Plan Page Fields imageBank metaFrame)
open Report (Word alloc)
open PadIntegral (Read)
open Reserve (Level)
open Unwind (rootSP)
open Captured.Pool (moveFields)

set_option maxRecDepth 32768
set_option maxHeartbeats 1600000

variable {b : BootConfig} {c : Cursors} {s x y z t u : State} {i a pa : PAddr}
    {l : Level} {bank : RamBank}

/-- The only ordinary writes are allocator fields and the two short
areas used by the encoder. The page and parent PTE are separately owned. -/
structure FrameWrites (m n : Memory) : Prop where
  shape : Allocation.Shape m n
  keep : ∀ {p k v}, Word m p k v →
    apart alloc 64 p k → apart (physical (rootSP+104)) 16 p k →
    apart (physical (rootSP+(-16))) 16 p k → Word n p k v

theorem FrameWrites.word {m n : Memory} {p : PAddr} {k : Nat} {v : BitVec (8*k)}
    (h : FrameWrites m n) (old : Word m p k v)
    (pool : apart alloc 64 p k := by decide +kernel)
    (arg : apart (physical (rootSP+104)) 16 p k := by decide +kernel)
    (spill : apart (physical (rootSP+(-16))) 16 p k := by decide +kernel) :
    Word n p k v :=
  h.keep old pool arg spill

theorem FrameWrites.read {m n : Memory} {p v : PAddr} (h : FrameWrites m n)
    (old : Read imageBank m p 8 v)
    (pool : apart alloc 64 (physical p) 8 := by decide +kernel)
    (arg : apart (physical (rootSP+104)) 16 (physical p) 8 := by decide +kernel)
    (spill : apart (physical (rootSP+(-16))) 16 (physical p) 8 := by decide +kernel) :
    Read imageBank n p 8 v :=
  ⟨old.1,h.keep old.2 pool arg spill⟩

theorem Slots.keep {m n : Memory} (h : Slots b m) (saved : FrameWrites m n) : Slots b n :=
  ⟨fun hit => saved.shape.has (h.space hit),saved.read h.table,saved.read h.flags,
    saved.read h.pages,saved.read h.root,saved.read h.startPtr,saved.read h.basePtr,
    saved.read h.mask,saved.read h.ppnMask,saved.read h.pad,saved.read h.start,saved.read h.source⟩

theorem preservedAt (lock : Reserve.Post s x) (update : Allocate.Post x y c l)
    (clear : Allocation.Memset.Post y z) (stored : Install.Post z t a)
    (read : Descend.Post t u a l) : FrameWrites s.mem u.mem := by
  have write := (lock.writes.widen (x := alloc) (k := 64) (Nat.le_refl _) (by omega)).trans update.writes
  rw [← clear.mem] at write
  rw [read.mem]
  obtain ⟨m,arg,spill⟩ := stored.trace
  exact ⟨(write.toShape.trans arg.toShape).trans spill.toShape,
    fun old pool sep scratch => spill.keep (arg.keep (write.keep old pool) sep) scratch⟩

namespace Live

theorem install (h : Live b c s i) (access : legal (s.regs.get 26) 8 bank = true)
    (addr : physical (s.regs.get 26) = pa)
    (lock : Reserve.Post s x) (update : Allocate.Post x y c l)
    (hit : (c.step 4096).1 = some a) (clear : Allocation.Memset.Post y z)
    (page : Page b a) : Install.Ready bank z a pa :=
  Install.afterClear h.sp h.space h.one access addr lock update hit clear page

theorem descend (h : Live b c s i) (p : Plan b)
    (lock : Reserve.Post s x) (update : Allocate.Post x y c l)
    (hit : (c.step 4096).1 = some a) (clear : Allocation.Memset.Post y z)
    (page : Page b a) (stored : Install.Post z t a) : Descend.Ready b.ram t a l := by
  apply Descend.afterInstall p page l _ _ stored
  · rw [clear.preserve 8 (by decide)]
    exact (update.page hit).1
  rw [clear.mem]
  exact update.writes.keep (lock.writes.keep h.mask.2 (by decide +kernel)) (by decide +kernel)

theorem advance (h : Live b c s i)
    (lock : Reserve.Post s x) (update : Allocate.Post x y c l)
    (clear : Allocation.Memset.Post y z) (stored : Install.Post z t a)
    (read : Descend.Post t u a l) : Live b (c.step 4096).2 u i := by
  have safe := preservedAt lock update clear stored read
  have fields : Fields b u.mem (c.step 4096).2.low.tail 0 (c.step 4096).2.high.tail metaFrame := by
    have prior := Commit.Post.fields update (lock.fields h.fields)
    rw [← clear.mem] at prior
    rw [read.mem]
    obtain ⟨_,arg,scratch⟩ := stored.trace
    exact moveFields (moveFields prior arg) scratch
  have same (j : BitVec 5) (ok : j ∉ [1,8,10,11,12,13,26,27]) (saved : j < 12 ∨ 16 < j) :
      u.regs.get j = s.regs.get j := by
    simp at ok
    rw [read.keeps j (by simp [ok]),stored.keeps j (by simp [ok]),clear.preserve j saved,
      update.keeps j (by simp [ok]),lock.regs]
    simp [RegMap.get,RegMap.set,ok]
  refine ⟨⟨h.toSlots.keep safe,fields,safe.word h.untracked,?_,?_,?_,?_,?_,?_,?_,read.mask,?_⟩,
    ?_,?_,?_⟩
  all_goals try unfold bootGP
  all_goals rw [same _ (by decide) (by decide)]
  exact h.sp
  exact h.info
  exact h.index
  exact h.allocator
  exact h.window
  exact h.linear
  exact h.one
  exact h.gp
  exact h.target
  exact h.delta
  exact h.base

end Live
end M0.Runtime.Metadata.Borrow.Captured
