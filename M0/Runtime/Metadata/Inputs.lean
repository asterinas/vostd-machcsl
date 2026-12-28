import M0.Runtime.Metadata.Table
import M0.Runtime.Transport.Suffix

/-! Restrict an arbitrary machine memory to the cells used from the
frame metadata entry onwards. No value is required of any stack byte. -/
namespace M0.Runtime.Metadata
open MachCSL LeanRV64D M0.Early M0.Regions.Normalize M0.Rust.PostFdt Report

set_option maxHeartbeats 1200000
set_option maxRecDepth 16384

structure Source (b : BootConfig) (m : Memory) : Prop where
  separate : View.separated m
  low : View.available m ⟨lower.toNat,0x1a8⟩
  high : View.available m ⟨savePA.toNat,0x28⟩
  contiguous : View.available m ⟨Report.info.toNat,0x3040⟩
  early : Word m earlyPA 4 2
  level : Word m Logger.logPA 1 8
  custom : Word m flag 1 0
  serial : Word m Rust.serialPA 4 2
  regions : Report.Regions b m

variable {b : BootConfig} {m : Memory}

theorem Source.small (h : Source b m) :
    ∃ xs ys vs, View.simulation.rel (work xs ys vs) m ∧
      encodes (Early.slice vs 0x38) (layoutFor b).regions := by
  obtain ⟨xs,hx⟩ := View.take h.low
  obtain ⟨ys,hy⟩ := View.take h.high
  obtain ⟨vs,hv⟩ := View.take h.contiguous
  refine ⟨xs,ys,vs,View.relate (disjoint _ _ _) h.separate ?_,
    (regions_iff h.separate hv).mp h.regions⟩
  intro s hs
  simp only [work,fixed,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact hx
  · exact hy
  · exact hv
  · exact extract h.early
  · exact extract h.level
  · exact extract h.custom
  exact extract h.serial

theorem containsWord {a : PAddr} {n : Nat} {x : BitVec (8*n)}
    (hm : View.separated m) (mem : slot a n x ∈ m) : Word m a n x := by
  have sub : View.Submem [slot a n x] m := by
    intro d hd
    obtain rfl := List.mem_singleton.mp hd
    exact ⟨_,mem,View.Subspan.refl _⟩
  have sep : View.separated [slot a n x] := by simp [View.separated]
  exact View.simulation.word (View.relate sep hm sub) (Simulation.single_word a n x)

theorem regions {xs ys : Bytes}
    (h : encodes (Early.slice vs 0x38) (layoutFor b).regions) :
    Report.Regions b (work xs ys vs) := by
  refine (regions_iff (disjoint _ _ _) (vs := vs) ?_).mpr h
  exact ⟨_,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
    View.Subspan.refl _⟩

end M0.Runtime.Metadata
