import M0.Runtime.Kspace.Table.Boot.Direct
import M0.Runtime.Kspace.Table.Boot.ScanArchive
import M0.Runtime.Kspace.Table.Cursor.Dfs.Open
import M0.Runtime.Kspace.Table.Cursor.Dfs.Root.Spec

/-! The narrow DFS visits the first empty child. The wide DFS
visits the root and can acquire every child lock in the requested
range. The required words come from the constructor's archive. -/
namespace M0.Runtime.Kspace.Table.Boot
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Iris.BI Iris.ProofMode
open Replenish.Cycle (RootPage)
open Cursor.Dfs

set_option maxRecDepth 65536
set_option maxHeartbeats 2500000

variable {img : Image} {b : BootConfig} {t u : State} {r : FreeRAM}
    {a : PAddr} {x : BitVec 32}

theorem Directed.page (h : Directed img b t r a x) : RootPage b a r (result b r a) := by
  obtain ⟨_,done,_⟩ := h
  exact done.page

theorem Directed.small (h : Directed img b t r a x) (_narrow : Cursor.wide b.limit = false) :
    Memset.Region b.ram (a+4096) 4096 ∧ a+4096 ∈ (result b r a).cache.used := by
  obtain ⟨_,done,_⟩ := h
  obtain ⟨_,_,_,_,installed,page⟩ := done
  have region := (page.pages.page _ (page.member 0)).1.2.1
  have hit := List.mem_reverse.mp (page.member 0)
  rw [neighbour installed page] at region hit
  exact ⟨region,hit⟩

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

theorem Directed.rootReady (h : Directed img b t r a x) (p : Plan b)
    (cov : Descriptor.covered b) (wide : Cursor.wide b.limit = true)
    (start : Start.Ready b t a (cursorDepth-240) (slice b.limit))
    (post : Start.Post b t u a (cursorDepth-240) (slice b.limit)) :
    owns (GF := GF) u.mem ⊢ ⌜Root.Ready t u (cursorDepth-240) (slice b.limit) h.page⌝ := by
  have fourth : (slice b.limit).depth = .fourth := by
    simp only [Cursor.Dfs.slice,wide,ite_true]
  have first : 256 ≤ (slice b.limit).first := by rw [Cursor.Dfs.sliceFirst,ite_eq_left wide]
  have lvl : Report.Word u.mem (Slot.pa b a 0 + 3) 1 4 := by
    have word := post.level
    rw [fourth] at word
    exact word
  have page := h.page
  obtain ⟨s,done,locked⟩ := h
  obtain ⟨_,_,_,closed,_,_⟩ := done
  have archive := closed.archive.directed p cursorRoom (by decide +kernel) wide locked
  have current := archive.started p start.room post
  have children : owns (GF := GF) u.mem ⊢ ⌜∀ j, Cursor.Node b u.mem (page.child j) 3⌝ := by
    apply Entails.trans _ pure_forall.2
    apply forall_intro
    intro j
    exact current.node p lvl (List.mem_reverse.mp (page.member j))
  iintro Hm
  ihave %nodes := children $$ Hm
  ipureintro
  exact ⟨start,post,fourth,first,Cursor.Dfs.sliceBound p cov,by decide +kernel,
    closed.mapped,nodes⟩

end M0.Runtime.Kspace.Table.Boot
