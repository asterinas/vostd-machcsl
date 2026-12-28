import M0.Runtime.Geometry.Publish
import M0.Runtime.Metadata.Inputs
import M0.Runtime.Allocation.Before

/-! Project a live boot memory to the select proof. The allocator frame
straddles savePA, an aligned boundary. The proof supplies each real
access from one of the two spans. No stack bytes or allocator payload
are required to be initially zero. -/

namespace M0.Runtime.Geometry.Selection
open MachCSL LeanRV64D M0.Bare M0.Early M0.Regions.Normalize M0.Rust.PostFdt
open M0.Runtime.Report M0.Runtime.View

set_option maxHeartbeats 2400000
set_option maxRecDepth 32768

structure Source (b : BootConfig) (m : Memory) : Prop where
  space : Allocation.Space b m
  lock : Word m alloc 4 0
  early : Word m earlyPA 4 2
  level : Word m Logger.logPA 1 0
  regions : Report.Regions b m

variable {b : BootConfig} {m : Memory} {vs : Bytes}

private theorem stack (s : Allocation.Space b m) {p : Interval} (ok : Aligned.Legal p)
    (fit : p.inside ⟨stackPA.toNat,0xa0⟩) : View.available m p := by
  have facts : (KA.stackTop - 0x280).toNat ≤ stackPA.toNat ∧
      (KA.stackTop - 0x280).toNat + 0x1a8 = savePA.toNat ∧
      savePA.toNat + 0x28 = stackPA.toNat + 0xa0 ∧ savePA.toNat % 8 = 0 := by decide +kernel
  obtain ⟨n,an⟩ := ok
  simp only [List.mem_cons,List.not_mem_nil,or_false] at n
  simp only [Interval.inside] at fit
  by_cases h : p.start < savePA.toNat
  · obtain ⟨x,hx,sub⟩ := s.low
    refine ⟨x,hx,Interval.trans ?_ sub⟩
    simp only [Interval.inside]
    rcases n with n | n | n | n <;> rw [n] at an ⊢ <;> omega
  obtain ⟨x,hx,sub⟩ := s.high
  refine ⟨x,hx,Interval.trans ?_ sub⟩
  simp only [Interval.inside]
  omega

private theorem smaller (has : hasSpan m ⟨Report.info,Copy.infoSize,vs⟩) :
    hasSpan m (Metadata.table vs) := by
  obtain ⟨d,hd,inc,bytes⟩ := has
  refine ⟨d,hd,Interval.trans ?_ inc,fun j hj => bytes j (Nat.lt_of_lt_of_le hj ?_)⟩
  · simp only [Metadata.table,area,Interval.inside]
    decide +kernel
  · change 0x3040 ≤ Copy.infoSize; decide +kernel

private theorem part {x y : Interval} (h : View.available m x) (inc : y.inside x) :
    View.available m y := by
  obtain ⟨p,hp,q⟩ := h
  exact ⟨p,hp,Interval.trans inc q⟩

/-- Memory projection at the allocator call is independent of the
number, values and ordering of the published rows. -/
theorem projectMemory (space : Allocation.Space b m)
    (lock : Word m alloc 4 0) (early : Word m earlyPA 4 2) (level : Word m Logger.logPA 1 0) :
    ∃ xs d vs : Bytes, Aligned.Rel (work xs d vs) m ∧
      hasSpan m ⟨Report.info,Copy.infoSize,vs⟩ := by
  obtain ⟨f,hf⟩ := exists_bytes space.sep
  obtain ⟨d,hd⟩ := View.take (base := alloc + 8) (n := 56)
    (part space.after (by unfold Interval.inside; decide +kernel))
  obtain ⟨vs,hv⟩ := View.take (base := Report.info) (n := Copy.infoSize)
    (part space.after (by unfold Interval.inside; decide +kernel))
  have tail : Submem (body d vs) m := by
    intro s hs
    simp only [body,Allocator.tableMem,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl|rfl|rfl|rfl
    · exact Metadata.extract lock
    · exact hd
    · exact hv
    · exact Metadata.extract early
    · obtain ⟨x,hx,inc,read⟩ := Metadata.extract level
      refine ⟨x,hx,inc,?_⟩
      intro j hj
      change j < 1 at hj
      obtain rfl : j = 0 := by omega
      exact read 0 (by decide)
  let xs := fun i => f (stackPA.toNat + i)
  refine ⟨xs,d,vs,⟨?_,space.sep,?_,f,?_,hf⟩,hv⟩
  · change footprint.Pairwise Interval.apart
    decide +kernel
  · intro p ok avail
    obtain left | right := available_cons.mp avail
    · exact stack space ok left
    obtain ⟨q,hq,inc⟩ := right
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hq
    obtain ⟨y,hy,c,_⟩ := tail u hu
    exact ⟨_,List.mem_map_of_mem hy,Interval.trans inc c⟩
  · refine fits_cons.mpr ⟨fun _ _ => rfl,?_⟩
    intro s hs
    obtain ⟨x,hx,sub⟩ := tail s hs
    exact sub.fits (hf x hx)

theorem Source.small (h : Source b m) :
    ∃ xs d vs : Bytes, Aligned.Rel (work xs d vs) m ∧
      encodes (slice vs 0x38) (layoutFor b).regions ∧
      hasSpan m ⟨Report.info,Copy.infoSize,vs⟩ := by
  obtain ⟨xs,d,vs,rel,hv⟩ := projectMemory h.space h.lock h.early h.level
  exact ⟨xs,d,vs,rel,(Metadata.regions_iff h.space.sep (smaller hv)).mp h.regions,hv⟩

end M0.Runtime.Geometry.Selection
