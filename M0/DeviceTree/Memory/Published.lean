import M0.DeviceTree.Memory.MemoryFrame

/-! Carry the entire DTB, read-only kernel data, FDT descriptor and
publication flag between iterator calls. No bytes outside a span are
required to agree. -/

namespace M0.Runtime.Reloc
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

namespace Discover
open Geometry M0.Rust.PostFdt View
local instance : Stack.Window := Stack.Window.deep

variable {m t : Memory} {s : Span} {dt : File} {pa : PAddr} {img : Image}

theorem asWord (sep : View.separated m) (has : hasSpan m s) :
    Report.Word m s.base s.len (read s.bytes 0 s.len) := by
  rw [View.field sep has (by simp [Span.covers])]
  simp [Span.read,Span.offset]

theorem asSpan (w : Report.Word m s.base s.len (read s.bytes 0 s.len)) : hasSpan m s := by
  obtain ⟨d,hd,le,eq⟩ := Metadata.extract w
  refine ⟨d,hd,le,?_⟩
  intro j hj
  have h : nthByte (read s.bytes 0 s.len) j = d.bytes (s.base.toNat-d.base.toNat+j) := eq j hj
  simpa only [nth_read _ _ _ _ hj,Nat.zero_add] using h

structure Published (img : Image) (pa : PAddr) (dt : File) (m : Memory) : Prop where
  file : hasSpan m (Node.blob pa dt)
  ro : hasSpan m ⟨initRoPA,initRoSize,roBytes img⟩
  desc : hasSpan m ⟨globalPA,56,Find.raw pa dt⟩
  flag : Report.Word m oncePA 4 2

theorem published {u : Bytes}
    (rel : View.simulation.rel (bytes u (tail img pa dt)) m)
    (flag : Report.Word m oncePA 4 2) : Published img pa dt m :=
  ⟨liftSpan rel ⟨_,List.mem_of_getElem? (i := 1) rfl,Subspan.refl _⟩,
   liftSpan rel ⟨_,List.mem_of_getElem? (i := 2) rfl,Subspan.refl _⟩,
   liftSpan rel ⟨_,List.mem_of_getElem? (i := 3) rfl,Subspan.refl _⟩,flag⟩

theorem Published.keep (h : Published img pa dt m) (sep : View.separated m)
    (hi : globalPA.toNat+56 ≤ pa.toNat)
    (preserve : ∀ {a n x}, Report.Word m a n x → initRoPA.toNat ≤ a.toNat →
      Report.Word t a n x) : Published img pa dt t := by
  have lo : initRoPA.toNat ≤ globalPA.toNat := by decide +kernel
  exact ⟨asSpan (preserve (asWord sep h.file)
    (Nat.le_trans lo (Nat.le_trans (Nat.le_add_right _ _) hi))),
    asSpan (preserve (asWord sep h.ro) (Nat.le_refl _)),
    asSpan (preserve (asWord sep h.desc) lo),preserve h.flag (by decide +kernel)⟩

theorem Published.afterDecode {s v : State} {b : BootConfig}
    (h : Published img pa dt s.mem) (sep : View.separated s.mem)
    (hi : globalPA.toNat+56 ≤ pa.toNat) (d : DecodeRoute.Done b s.mem v) :
    Published img pa dt v.mem := by
  apply h.keep sep hi
  intro a n x w lo
  apply d.keep w
  constructor
  · exact Or.inl (Nat.le_trans (show DecodeStart.region.start + DecodeStart.region.len ≤
      initRoPA.toNat by decide +kernel) lo)
  intro q hq
  have bound : ∀ q ∈ DecodeStore.footprint, q.start+q.len ≤ initRoPA.toNat := by decide +kernel
  exact Or.inl (Nat.le_trans (bound q hq) lo)

theorem Published.relate {st : Bytes} (h : Published img pa dt m)
    (hi : globalPA.toNat+56 ≤ pa.toNat) (sep : View.separated m)
    (has : hasSpan m (span st)) :
    View.simulation.rel (bytes st (tail img pa dt)) m := by
  refine View.relate (separated img dt st hi) sep ?_
  intro s hs
  simp only [bytes,tail,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl
  · exact has
  · exact h.file
  · exact h.ro
  exact h.desc

end Discover

end M0.Runtime.Reloc
