import M0.Runtime.Metadata.Borrow.Grow.Spec

/-! Accounting for the ordinary writes and the child selected by the
load after a successful descent. -/
namespace M0.Runtime.Metadata.Borrow.Grow
open MachCSL LeanRV64D M0.Early M0.Mapped Pools Allocation
open Iris Iris.BI Iris.ProofMode
open Reserve (Level)
open Captured (Live Supply FrameWrites)
set_option maxRecDepth 65536
set_option maxHeartbeats 1600000
variable {b : BootConfig} {c : Cursors} {r : FreeRAM} {s x y z t u : State}
    {i a pa : PAddr} {l : Level} {bank : RamBank}

theorem child_eq : child c = some a ↔ (c.step 4096).1 = some a ∧ a.toNat + 4096 ≤ linearLimit := by
  simp [child,Option.filter_eq_some_iff]

theorem Post.stopped (miss : child c = none) (done : Request s y c l) :
    Post b c r i l s y := by
  refine ⟨?_,fun _ => done,fun h => by rw [miss] at h; contradiction⟩
  obtain ⟨v,lock,selected⟩ := done
  have w := (lock.writes.widen (x := Report.alloc) (k := 64) (Nat.le_refl _) (by omega)).trans
    selected.writes
  exact ⟨w.toShape,fun old sep _ _ => w.keep old sep⟩

theorem Post.installed (p : Plan b) (live : Live b c s i)
    (selected : child c = some a) (lock : Reserve.Post s x) (alloc : Allocate.Post x y c l)
    (clear : Captured.Filled b y z c r a) (stored : Install.Post z t a)
    (read : Descend.Post t u a l) : Post b c r i l s u := by
  have h := live.advance lock alloc clear.post stored read
  obtain ⟨ok,eq⟩ := Descend.postAccess p clear.page read
  have va := (read.keeps 18 (by decide)).symm.trans h.target
  rw [va] at eq
  refine ⟨Captured.preservedAt lock alloc clear.post stored read,?_,?_⟩
  · rw [selected]; intro h; contradiction
  intro d hd
  cases Option.some.inj (hd.symm.trans selected)
  exact ⟨h,clear.next,clear.page,ok,eq⟩

theorem Post.extensions (post : Post b c r i l s u) (info : Captured.Extensions s.mem) :
    Captured.Extensions u.mem :=
  ⟨post.writes.word info.ready,post.writes.shape.has info.mask⟩

theorem Advanced.ready (h : Advanced b c r i a l u) (index : Descend.destReg l = 26) :
    Ready b (c.step 4096).2 (r.takeRange a 4096) u i b.ram (slots b i a l) :=
  ⟨h.live,h.supply,by rw [← index]; exact h.access,by rw [← index]; exact h.addr⟩

end M0.Runtime.Metadata.Borrow.Grow
