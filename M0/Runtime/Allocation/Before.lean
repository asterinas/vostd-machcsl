import M0.Runtime.Allocation.Space

/-! The state-dependent inputs to the AP theorem consist of ordinary
memory words. All accessibility obligations follow from the span layout,
including arbitrarily many backing pages and every padding word. -/

namespace M0.Runtime.Allocation
open M0.Regions.Normalize
open MachCSL LeanRV64D M0.Early M0.Runtime.Report M0.Runtime.View

set_option maxHeartbeats 2800000
set_option maxRecDepth 32768

structure Contents (b : BootConfig) (m : Memory) : Prop where
  lock : Word m alloc 4 0
  active : Word m (alloc+8) 8 1
  base : Word m (alloc+0x10) 8 (table b)
  limit : Word m (alloc+0x18) 8 (Pools.lowEnd (layoutFor b))
  second : Word m (alloc+0x20) 8 (Pools.highStart (layoutFor b))
  high : Word m (alloc+0x28) 8 (Pools.highEnd (layoutFor b))
  cursor : Word m bump 8 (table b)
  last : Word m (alloc+0x38) 8 (Pools.highStart (layoutFor b))
  slice : Word m storages 8 0
  length : Word m (storages+8) 8 0
  state : Word m flag 4 0
  offset : Word m (wordAt sourcePA apHartWord) 8 0xffffffff00000000
  mode : Word m (wordAt sourcePA flushWord) 8 8
  id : Word m current 4 0

variable {b : BootConfig} {m : Memory}

theorem Space.before (space : Space b m) {allowHigh : Bool} (p : Plan b allowHigh) (bound : metaStart b ≤ linearLimit)
    (c : Contents b m) : Before b m := by
  have slot : Has m savedPC 8 := hasInside space.low (by unfold Interval.inside; decide +kernel)
  have lock : Whole alloc 4 m := wholeWord space.sep ⟨_,c.lock⟩
  have whole : Whole flag 4 m := wholeWord space.sep ⟨_,c.state⟩
  have count : Has m num 4 := hasWord space.count
  refine ⟨space.stack, ⟨slot,lock,c.lock,c.active,c.base,c.limit,c.second,c.high,c.cursor,c.last⟩,
    ⟨c.slice,c.length,c.state,whole⟩, ⟨_,c.id⟩,count,fun _ =>
    ⟨⟨c.offset,c.mode,?_⟩,space.backing p bound,space.cells p⟩⟩
  have cpu := space.source cpuWord (by decide +kernel)
  obtain ⟨v,hv⟩ := cpu
  have hz := field32 (p := current) (off := cpuPart) hv space.sep (by decide +kernel) (by decide +kernel)
  exact ⟨v,hv,congrArg Prod.fst (Option.some.inj (hz.symm.trans c.id))⟩

section Runtime

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat}
  (i : Input machine dt pa fw) (img : Image)

theorem spaceBody (ra : PAddr) (r q : RegMap)
    (sep : View.separated (i.tailBody img ra r q)) : Space i.config (i.tailBody img ra r q) := by
  refine ⟨sep,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · refine View.available_cons.mpr (.inl ?_)
    simp only [Interval.inside,area]
    decide +kernel
  · refine ⟨⟨Rust.PostFdt.savePA.toNat,72⟩,?_,by unfold Interval.inside; decide +kernel⟩
    simp [Input.tailBody,area]
  · refine ⟨_,?_,show Interval.inside _ _ from ⟨Nat.le_refl _,Nat.le_refl _⟩⟩
    simp [Input.tailBody,area]
  · intro idx
    refine ⟨_,?_,show Interval.inside _ _ from ⟨Nat.le_refl _,Nat.le_refl _⟩⟩
    have choices : idx = 0 ∨ idx = 1 ∨ idx = 2 := by omega
    rcases choices with rfl|rfl|rfl <;> simp [Input.tailBody]
  all_goals
    refine ⟨_,?_,show Interval.inside _ _ from ⟨Nat.le_refl _,Nat.le_refl _⟩⟩
    simp [Input.tailBody,area]

theorem spaceTail (k : Fin i.config.harts) (f : RegFile) (r old : RegMap)
    (sep : View.separated (i.tailMem k img f r old)) :
    Space i.config (i.tailMem k img f r old) := by
  let q := Rust.Fdt.returnRegs (Rust.fdtRegsAt pa old) (Dtb.byte dt)
  have split : i.tailMem k img f r old = i.tailBody img (f .x1) r q ++
      [Input.hartSpan (i.hart k).val] := rfl
  have small : View.separated (i.tailBody img (f .x1) r q) := by
    unfold View.separated at sep ⊢
    rw [split,List.map_append,List.pairwise_append] at sep
    exact sep.1
  have body := spaceBody i img _ _ _ small
  have lift {d : Interval} (h : View.available (i.tailBody img (f .x1) r q) d) :
      View.available (i.tailMem k img f r old) d := by
    obtain ⟨w,hw,inc⟩ := h
    refine ⟨w,?_,inc⟩
    rw [split,List.map_append]
    exact List.mem_append_left _ hw
  exact ⟨sep,lift body.low,lift body.high,lift body.data,fun idx => lift (body.gaps idx),
    lift body.globals,lift body.once,lift body.arena,lift body.listId,lift body.count,lift body.logger⟩

end Runtime
end M0.Runtime.Allocation
