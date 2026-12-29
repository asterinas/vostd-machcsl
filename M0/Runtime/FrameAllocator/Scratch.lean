import M0.Runtime.FrameAllocator.Start.Spec

/-! The iterators use two disjoint scratch areas. The four endpoints
taken from the early allocator and the empty third interval sit in
between them. Preserve these separately even through repeated steps. -/
namespace M0.Runtime.FrameAllocator
open MachCSL M0.Early Metadata Metadata.Borrow Allocation Pools
open M0.Regions.Normalize
open Take (stack)
open Report (Word)

abbrev scratchPA := physical (stack+80)
abbrev pairPA := physical (stack+16)
abbrev Scratch (m n : Memory) := Writes m n scratchPA 288

structure Edit (m n : Memory) : Prop extends Shape m n where
  framed : ∀ {a k v}, Word m a k v → apart pairPA 16 a k → apart scratchPA 288 a k →
    Word n a k v

namespace Edit

variable {m n t : Memory}

theorem refl (m : Memory) : Edit m m := ⟨.refl _,fun old _ _ => old⟩

theorem scratch (w : Scratch m n) : Edit m n := ⟨w.toShape,fun old _ sep => w.keep old sep⟩

theorem pair (w : Writes m n pairPA 16) : Edit m n := ⟨w.toShape,fun old sep _ => w.keep old sep⟩

theorem trans (a : Edit m n) (b : Edit n t) : Edit m t :=
  ⟨a.toShape.trans b.toShape,fun old x y => b.framed (a.framed old x y) x y⟩

theorem keep {a k v} (h : Edit m t) (old : Word m a k v)
    (pair : apart pairPA 16 a k := by decide +kernel)
    (scratch : apart scratchPA 288 a k := by decide +kernel) :
    Word t a k v :=
  h.framed old pair scratch

theorem broad (h : Edit m t) : Writes m t pairPA 352 := by
  refine ⟨h.toShape,?_⟩
  intro a k v old sep
  apply h.framed old
  · exact sep.imp (fun l => Nat.le_trans (by decide +kernel) l) id
  exact sep.imp (fun l => Nat.le_trans (by decide +kernel) l)
    (fun r => Nat.le_trans r (by decide +kernel))

theorem inputs {rs : List Region} {a : Arena} {low high : PAddr}
    (h : Edit m t) (old : Inputs rs a low high m) : Inputs rs a low high t := by
  have carry {v x : PAddr} (r : PadIntegral.Read imageBank m v 8 x)
      (before : apart pairPA 16 (physical v) 8 := by decide +kernel)
      (after : apart scratchPA 288 (physical v) 8 := by decide +kernel) :
      PadIntegral.Read imageBank t v 8 x := ⟨r.1,h.keep r.2 before after⟩
  exact ⟨old.table.keep h.broad,fun slot => h.has (old.space slot),
    ⟨carry old.cached.first,carry old.cached.cursor,carry old.cached.second,carry old.cached.last⟩,
    ⟨carry old.empty.lo,carry old.empty.hi⟩⟩

end Edit
end M0.Runtime.FrameAllocator
