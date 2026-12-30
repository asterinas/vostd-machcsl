import M0.Runtime.Kspace.Table.Cursor.Dfs.Root.Trace

/-! One recursion modifies exactly one metadata lock and the recursive
stack footprint. Previous lock words survive by sibling separation. -/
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

variable {x : BitVec 32}

structure Effect (b : BootConfig) (m m' : Memory) (d : Nat) (z : PAddr) (x : BitVec 32) :
    Prop where
  space : Walk.StackSpace m'
  keep : ∀ {q n w}, Word m q n w → Away b d z q n → Word m' q n w
  lock : Word m (field b z) 4 x
  clear : x &&& 255 = 0
  locked : Word m' (field b z) 4 (x ^^^ 1)

theorem Effect.ofCall (p : Plan b) (h : Ready s u d r page)
    (pre : Descend.Ready b t z d r i .third x)
    (call : Descend.Post b t v z d r i .third x)
    (push : Start.Post b v w z (d-128) (Descend.child r i .third)) :
    Effect b t.mem w.mem d z x := by
  obtain ⟨_,acquire,spill⟩ := call.edits
  refine ⟨push.space,fun word sep =>
    push.writes.keep (spill.keep (acquire.keep word sep.lock) sep.spill) sep.callee,
    pre.lock,pre.clear,push.writes.keep call.lock ?_⟩
  have low := pre.frame.afterDataAt p 0 (by decide)
  have endStack := stackBelow
  have top := h.room.beginAt
  have := h.room.upper
  exact .inl (by rw [fieldNat p pre.frame]; omega)

theorem Trace.add (p : Plan b) (h : Ready s u d r page) (old : Trace u.mem m d r page i)
    (hit : i = slot j) (lo : r.first ≤ i) (edit : Effect b m m' d (page.child j) x) :
    Trace u.mem m' d r page (i+1) := by
  have now : touched r (i+1) j := ⟨by omega,by omega⟩
  refine ⟨edit.space,?_,?_⟩
  · intro q n y word sep
    exact edit.keep (old.keep word fun k hk =>
      sep k ⟨hk.1,Nat.lt_succ_of_lt hk.2⟩) (sep j now)
  intro k hk
  by_cases eq : j = k
  · subst k
    exact ⟨x,old.origin p h (Nat.le_of_eq hit) edit.lock,edit.clear,edit.locked⟩
  have diff : slot j ≠ slot k := fun same => eq (Fin.ext (Nat.add_left_cancel same))
  have before : touched r i k := ⟨hk.1,by have := hk.2; omega⟩
  obtain ⟨y,word,low,locked⟩ := old.locks k before
  exact ⟨y,word,low,edit.keep locked (Away.sibling p h eq)⟩

theorem Live.initial (h : Ready s u d r page) : Live u u d r page r.first := by
  refine ⟨fun _ _ => rfl,h.post.space,fun word _ => word,?_⟩
  intro j prev
  exact False.elim (Nat.not_le_of_lt prev.2 prev.1)

theorem Live.step (h : Live u v d r page (i+1)) (step : Step.Post v w a r i) :
    Live u w d r page (i+1) := by
  have sep : ∀ x ∈ ([2,3,4,8,9,18,19,21,27] : List (BitVec 5)), x ∉ [20,23,24,25,26] :=
    by decide +kernel
  exact ⟨fun k hit => (step.keeps k (sep k hit)).trans (h.regs k hit),
    by rw [step.mem]; exact h.trace⟩

end M0.Runtime.Kspace.Table.Cursor.Dfs.Root
