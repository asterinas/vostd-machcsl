import M0.Runtime.Kspace.Table.Cursor.Dfs.Root.Effect
import M0.Runtime.Kspace.Table.Cursor.Dfs.Empty.Link

/-! The current PTE identifies the next child to visit. A complete
recursive call leaves the parent's callee-saved registers unchanged
and records the acquired lock before the back-edge. -/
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

variable {c : State} {x : BitVec 32}

theorem pick (h : Ready s u d r page) (lo : r.first ≤ i) (more : i < r.stop) :
    ∃ j : Fin 256, i = slot j := by
  have := h.high
  have := (Start.Slice.indices h.start.valid).2
  exact ⟨⟨i-256,by omega⟩,by simp only [slot]; omega⟩

theorem decode (p : Plan b) (h : Ready s u d r page) (live : Live u t d r page i)
    (load : Read.Post t v (Encode.encoded (page.child j) 0)) :
    Decode.Ready b v a (page.child j) := by
  have same (k : BitVec 5) (hit : k ∈ [2,3,4,8,9,18,19,21,27] := by decide)
      (ok : k ∉ [10,11] := by decide) : v.regs.get k = u.regs.get k :=
    (load.keeps k ok).trans (live.regs k hit)
  refine ⟨h.start.frame,⟨r.depth.level,?_,?_⟩,(same 21).trans h.post.node,page.fits j,
    load.pte,(same 27).trans h.post.bias,?_⟩
  · rw [load.mem]; exact live.trace.level p h
  · rw [h.fourth]; decide
  rw [same 2,h.post.stack,load.mem]
  exact live.trace.mask p h

theorem invoke (p : Plan b) (h : Ready s u d r page) (live : Live u t d r page i)
    (pt : Step.Ready t a r i) (idx : i = slot j)
    (load : Read.Post t v (Encode.encoded (page.child j) 0))
    (arg : Decode.Post v w (page.child j)) :
    ∃ x, Descend.Ready b w (page.child j) d r i .third x := by
  have same (k : BitVec 5) (hit : k ∈ [2,3,4,8,9,18,19,21,27] := by decide)
      (ok : k ∉ [10,11] := by decide) : v.regs.get k = u.regs.get k :=
    (load.keeps k ok).trans (live.regs k hit)
  exact Descend.fromDecode arg (pt.afterRead load).toPoint h.start.room
    ((same 2).trans h.post.stack) (by rw [load.mem]; exact live.trace.space)
    ((same 9).trans h.post.low) ((same 8).trans h.post.high)
    (by rw [load.mem]; exact live.trace.nextNode p h (Nat.le_of_eq idx))

def preserved : List (BitVec 5) := [2,3,4,8,9,18,19,20,21,22,23,24,25,26,27]

theorem retained {f : State} {pte : PAddr} (load : Read.Post t v pte)
    (arg : Decode.Post v w z) (call : Descend.Post b w c z d r i .third x)
    (back : Empty.Restored c f) : ∀ k ∈ preserved, f.regs.get k = t.regs.get k := by
  have sep : ∀ k ∈ preserved,
      (k = 3 ∨ k = 4 ∨ k ∈ [1,2,8,9,18,19,20,21,22,23,24,25,26,27]) ∧
      k ∉ [1,5,10,11,12,13,14,15,16,17] ∧ k ∉ [10,11,12] ∧ k ∉ [10,11] :=
    by decide +kernel
  intro k hit
  obtain ⟨which,ok,ok',ok''⟩ := sep k hit
  rw [← load.keeps k ok'',← arg.keeps k ok',← call.keeps k ok]
  rcases which with rfl | rfl | restored
  · exact back.gp
  · exact back.tp
  exact back.regs _ restored

theorem returned {f g : State} (p : Plan b) (h : Ready s u d r page)
    (lo : r.first ≤ i) (idx : i = slot j) (pt : Step.Ready t a r i)
    (live : Live u t d r page i) (load : Read.Post t v (Encode.encoded (page.child j) 0))
    (arg : Decode.Post v w (page.child j))
    (pre : Descend.Ready b w (page.child j) d r i .third x)
    (call : Descend.Post b w c (page.child j) d r i .third x)
    (push : Start.Post b c g (page.child j) (d-128) (Descend.child r i .third))
    (back : Empty.Post c g f) : Step.Ready f a r i ∧ Live u f d r page (i+1) := by
  have same := retained load arg call back.toRestored
  have stepRegs : ∀ k ∈ ([20,22,23,24,25,26] : List (BitVec 5)), k ∈ preserved := by decide +kernel
  have liveRegs : ∀ k ∈ ([2,3,4,8,9,18,19,21,27] : List (BitVec 5)), k ∈ preserved := by decide +kernel
  have change := Effect.ofCall p h pre call push
  rw [arg.mem,load.mem] at change
  refine ⟨⟨pt.toPoint.retained fun k hit => same k (stepRegs k hit),pt.more,pt.limit⟩,
    (fun k hit => (same k (liveRegs k hit)).trans (live.regs k hit)),?_⟩
  rw [back.mem]
  exact live.trace.add p h idx lo change

end M0.Runtime.Kspace.Table.Cursor.Dfs.Root
